import Canon.AlgebraicTopology.Spectrum.Diagram.Stable
import Canon.Models.DiagramSpectra.Examples
import Canon.Models.DiagramSpectra.LevelZero
import Canon.Models.DiagramSpectra.Spectrification

/-!
# Tests of stable equivalences of diagram spectra

Over `N` the spectra are prespectra and the sphere monoid multiplies by juxtaposition of
coordinates.  The point spectrum and the spectrification of the sphere prespectrum are Ω-spectra;
`S⁰` in level zero with points above is not.  The map of the latter to the point is a stable
equivalence and not a level equivalence, and neither map between the point and the spectrified
sphere is a stable equivalence.
-/

noncomputable section

namespace DiagramSpectraSanity

open CategoryTheory MonoidalCategory Limits KTop KTopStar Topology OnePoint DiagramSpectra
open DiagramSpectraModels

universe w

attribute [local instance] DiagramSpectraModels.homTopology

section General

variable {D : Type w} [Category.{0} D] [∀ d e : D, TopologicalSpace (d ⟶ e)]

/-- A based continuous functor takes a base object to a point. -/
theorem isDSpace_subsingleton {X : D ⥤ TObj.{0}} (hX : IsDSpace X) {z : D} (hz : IsZero z) :
    Subsingleton (X.obj z).obj.right :=
  hX.2 z hz

/-- The constant functor at a space with two points is not a `D`-space over a category with a
base object. -/
theorem not_isDSpace_const {z : D} (hz : IsZero z) :
    ¬ IsDSpace ((Functor.const D).obj (sphereObj 0)) := fun h =>
  infty_ne_coe (Fin.elim0 : Fin 0 → ℝ)
    (congrArg (fromK (T := OnePoint (Fin 0 → ℝ))) ((h.2 z hz).elim (toK ∞) skyPoint))

variable [MonoidalCategory D]

/-- In a monoid the unit is nontrivial on the left: if every product with the unit on the left is
the base point, so is every point. -/
theorem eq_base_of_mul_left_const (S : DMonoid D) (d : D) (a : (S.space.obj d).obj.right)
    (h : ap (S.mul (𝟙_ D) d).right (smk (ap S.unit.right s0one) a) = base _) :
    a = base (S.space.obj d).obj := by
  have h1 := S.one_mul d a
  rw [h] at h1
  exact h1.symm.trans (ap_base (S.space.map (λ_ d).hom).hom)

/-- In a monoid the unit is nontrivial on the right. -/
theorem eq_base_of_mul_right_const (S : DMonoid D) (d : D) (a : (S.space.obj d).obj.right)
    (h : ap (S.mul d (𝟙_ D)).right (smk a (ap S.unit.right s0one)) = base _) :
    a = base (S.space.obj d).obj := by
  have h1 := S.mul_one d a
  rw [h] at h1
  exact h1.symm.trans (ap_base (S.space.map (ρ_ d).hom).hom)

/-- In the monoid `S(𝟙)` a left inverse of a point is equal to a right inverse of it. -/
theorem left_inverse_eq_right_inverse (S : DMonoid D) {a b c : (S.space.obj (𝟙_ D)).obj.right}
    (hl : pointMap (S.space.map (λ_ (𝟙_ D)).hom) (ap (S.mul (𝟙_ D) (𝟙_ D)).right (smk b a)) =
      ap S.unit.right s0one)
    (hr : pointMap (S.space.map (λ_ (𝟙_ D)).hom) (ap (S.mul (𝟙_ D) (𝟙_ D)).right (smk a c)) =
      ap S.unit.right s0one) : b = c := by
  have hid : ∀ {d : D} (x : (S.space.obj d).obj.right), pointMap (S.space.map (𝟙 d)) x = x :=
    fun x => by rw [CategoryTheory.Functor.map_id]; rfl
  have hcomp : ∀ {d d' d'' : D} (f : d ⟶ d') (g : d' ⟶ d'') (x : (S.space.obj d).obj.right),
      pointMap (S.space.map g) (pointMap (S.space.map f) x) = pointMap (S.space.map (f ≫ g)) x :=
    fun f g x => by rw [CategoryTheory.Functor.map_comp]; rfl
  have hb := S.mul_one (𝟙_ D) b
  rw [← unitors_equal, ← hr] at hb
  conv at hb =>
    lhs
    rw [← hid b]
  rw [S.mul_natural, ← S.mul_assoc, hcomp, hcomp, id_tensorHom, triangle_assoc, ← unitors_equal,
    ← tensorHom_id, ← hcomp, ← S.mul_natural, hl, hid, S.one_mul] at hb
  exact hb.symm

/-- Morphisms joined by a path act on a monoid by joined maps. -/
theorem joined_monoid_map_of_joined (S : DMonoid D) {d e : D} {f g : d ⟶ e}
    (h : Joined f g) (x : (S.space.obj d).obj.right) :
    Joined (pointMap (S.space.map f) x) (pointMap (S.space.map g) x) := by
  obtain ⟨γ⟩ := h
  refine ⟨⟨⟨fun t => pointMap (S.space.map (γ t)) x, ?_⟩, ?_, ?_⟩⟩
  · exact (S.isDSpace.1 d e).comp
      (continuous_toK_of_compact (g := fun t => (γ t, x)) (γ.continuous.prodMk continuous_const))
  · exact congrArg (fun m => pointMap (S.space.map m) x) γ.source
  · exact congrArg (fun m => pointMap (S.space.map m) x) γ.target

/-- The unit does not kill points of a spectrum. -/
theorem eq_base_of_act_unit_const {S : DMonoid D} (X : Spectra S) (d : D)
    (x : (X.space.obj d).obj.right)
    (h : ap (X.σ d (𝟙_ D)).right (smk x (ap S.unit.right s0one)) = base _) :
    x = base (X.space.obj d).obj := by
  have h1 := X.σ_one d x
  rw [h] at h1
  exact h1.symm.trans (ap_base (X.space.map (ρ_ d).hom).hom)

/-- If a point of the monoid kills a point of a spectrum, so does every product beginning with
it. -/
theorem act_mul_eq_base {S : DMonoid D} (X : Spectra S) {d e f : D}
    (x : (X.space.obj d).obj.right) (a : (S.space.obj e).obj.right) (b : (S.space.obj f).obj.right)
    (h : ap (X.σ d e).right (smk x a) = base _) :
    ap (X.σ d (e ⊗ f)).right (smk x (ap (S.mul e f).right (smk a b))) = base _ := by
  rw [← X.σ_assoc, h, smk_base_left, ap_base]
  exact ap_base (X.space.map (α_ d e f).hom).hom

/-- If a morphism kills a point of the monoid, it kills on the spectrum every product with that
point: the action is equivariant in the second object too. -/
theorem map_act_eq_base {S : DMonoid D} (X : Spectra S) {d e e' : D} (g : e ⟶ e')
    (x : (X.space.obj d).obj.right) (a : (S.space.obj e).obj.right)
    (h : pointMap (S.space.map g) a = base _) :
    pointMap (X.space.map (𝟙 d ⊗ₘ g)) (ap (X.σ d e).right (smk x a)) = base _ := by
  rw [← X.σ_natural (𝟙 d) g x a, h, smk_base_right, ap_base]

/-- Maps of spectra which agree at `d` agree at `d ⊗ e` when the action of `S(e)` on `X(d)`
reaches every point there. -/
theorem eqOn_of_generated {S : DMonoid D} {X Y : Spectra S} (f g : X ⟶ Y) {d e : D}
    (h : ∀ x, pointMap (f.app.app d) x = pointMap (g.app.app d) x)
    (hgen : ∀ z, ∃ x a, ap (X.σ d e).right (smk x a) = z) (z : (X.space.obj (d ⊗ e)).obj.right) :
    pointMap (f.app.app (d ⊗ e)) z = pointMap (g.app.app (d ⊗ e)) z := by
  obtain ⟨x, a, rfl⟩ := hgen z
  exact (f.comm d e x a).symm.trans
    ((congrArg (fun y => ap (Y.σ d e).right (smk y a)) (h x)).trans (g.comm d e x a))

/-- A monoid is a spectrum over itself, with its product as action. -/
theorem action_self (S : DMonoid D) (d e : D) (a : (S.space.obj d).obj.right)
    (b : (S.space.obj e).obj.right) :
    ap ((selfSpectrum S).σ d e).right (smk a b) = ap (S.mul d e).right (smk a b) :=
  rfl

/-- The space of a monoid at a base object is a point. -/
theorem subsingleton_of_isZero (S : DMonoid D) {z : D} (hz : IsZero z) :
    Subsingleton (S.space.obj z).obj.right :=
  S.isDSpace.2 z hz

/-- Morphisms joined by a path carry each point of a spectrum to points joined by a path. -/
theorem joined_map_of_joined {S : DMonoid D} (X : Spectra S) {d e : D} {f g : d ⟶ e}
    (h : Joined f g) (x : (X.space.obj d).obj.right) :
    Joined (pointMap (X.space.map f) x) (pointMap (X.space.map g) x) := by
  obtain ⟨γ⟩ := h
  refine ⟨⟨⟨fun t => pointMap (X.space.map (γ t)) x, ?_⟩, ?_, ?_⟩⟩
  · exact (X.isDSpace.1 d e).comp
      (continuous_toK_of_compact (g := fun t => (γ t, x)) (γ.continuous.prodMk continuous_const))
  · exact congrArg (fun m => pointMap (X.space.map m) x) γ.source
  · exact congrArg (fun m => pointMap (X.space.map m) x) γ.target

variable {S : DMonoid D} (ι : Discrete ℕ ⥤ D) [ι.Monoidal]
  (θ : S.space.obj (ι.obj ⟨1⟩) ≅ circle) {X Y Z : Spectra S}

/-- Every level equivalence is a stable equivalence. -/
theorem isStableEquivalence_levelEquivalence {f : X ⟶ Y} (hf : levelEquivalences ι f) :
    IsStableEquivalence ι θ f :=
  isStableEquivalence_of_level ι θ hf

/-- The identity is a stable equivalence. -/
theorem isStableEquivalence_id : IsStableEquivalence ι θ (𝟙 X) :=
  isStableEquivalence_of_level ι θ fun _ => isWeakHomotopyEquiv_id

/-- Stable equivalences satisfy two out of three. -/
theorem isStableEquivalence_two_of_three (f : X ⟶ Y) (g : Y ⟶ Z) :
    (IsStableEquivalence ι θ f → IsStableEquivalence ι θ g → IsStableEquivalence ι θ (f ≫ g)) ∧
    (IsStableEquivalence ι θ f → IsStableEquivalence ι θ (f ≫ g) → IsStableEquivalence ι θ g) ∧
    (IsStableEquivalence ι θ g → IsStableEquivalence ι θ (f ≫ g) → IsStableEquivalence ι θ f) :=
  ⟨isStableEquivalence_comp ι θ, isStableEquivalence_of_comp_left ι θ,
    isStableEquivalence_of_comp_right ι θ⟩

/-- A stable equivalence between Ω-spectra becomes an isomorphism in the level homotopy
category. -/
theorem isIso_Q_of_omega {f : X ⟶ Y} (hf : IsStableEquivalence ι θ f)
    (hX : IsOmegaSpectrum ι θ X) (hY : IsOmegaSpectrum ι θ Y) :
    IsIso ((levelEquivalences (S := S) ι).Q.map f) :=
  isIso_of_isStableEquivalence ι θ hf hX hY

/-- A stable equivalence between Ω-spectra is bijective on path components at every level. -/
theorem bijective_components_of_omega {f : X ⟶ Y} (hf : IsStableEquivalence ι θ f)
    (hX : IsOmegaSpectrum ι θ X) (hY : IsOmegaSpectrum ι θ Y) (n : ℕ) :
    Function.Bijective (levelMap ι f n).onPathComponents :=
  bijective_onPathComponents ι θ hf hX hY n

/-- The point spectrum is an Ω-spectrum. -/
theorem isOmegaSpectrum_point : IsOmegaSpectrum ι θ (pointSpectrum S) :=
  isOmegaSpectrum_pointSpectrum ι θ

end General

section Continuity

/-- The functor `toggle` is a `D`-space for the discrete topology on morphisms. -/
theorem isDSpace_toggle_discrete :
    @IsDSpace Toggle _ (fun _ _ => ⊥) toggle := by
  let : ∀ d e : Toggle, TopologicalSpace (d ⟶ e) := fun _ _ => ⊥
  have : ∀ d e : Toggle, DiscreteTopology (d ⟶ e) := fun _ _ => ⟨rfl⟩
  refine ⟨fun d e => ?_, fun z hz => ?_⟩
  · have h : Continuous fun p : (d ⟶ e) × (toggle.obj d).obj.right =>
        pointMap (toggle.map p.1) p.2 :=
      continuous_prod_of_discrete_left.2 fun m =>
        (toggle.map m).hom.right.hom.hom.continuous
    exact h.comp WithGeneratedByTopology.continuous_equiv
  · exact (zero_ne_one (α := ZMod 2)
      (hz.eq_of_src (Y := z) (0 : ZMod 2) (1 : ZMod 2))).elim

/-- The same functor is not continuous for the indiscrete topology on morphisms. -/
theorem not_isDSpace_toggle_indiscrete :
    ¬ @IsDSpace Toggle _ (fun _ _ => ⊤) toggle := by
  let : ∀ d e : Toggle, TopologicalSpace (d ⟶ e) := fun _ _ => ⊤
  intro h
  let star : Toggle := SingleObj.star _
  let m : unitInterval → (star ⟶ star) := fun t => if t = 0 then (0 : ZMod 2) else (1 : ZMod 2)
  have hc : Continuous fun t : unitInterval =>
      fromK (T := OnePoint PUnit.{1}) (pointMap (toggle.map (m t)) s0one) :=
    WithGeneratedByTopology.continuous_equiv.comp ((h.1 star star).comp
      (continuous_toK_of_compact (g := fun t => (m t, s0one))
        (continuous_top.prodMk continuous_const)))
  have : DiscreteTopology (OnePoint PUnit.{1}) := discreteTopology_of_subsingleton
  have h01 := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  simp only [m, if_pos rfl, if_neg (one_ne_zero : (1 : unitInterval) ≠ 0)] at h01
  exact infty_ne_coe PUnit.unit h01

end Continuity

section Prespectra

/-- The sphere monoid juxtaposes finite points. -/
theorem sphereMonoid_mul_coe (m n : ℕ) (v : Fin m → ℝ) (w : Fin n → ℝ) :
    ap (sphereMonoid.mul ⟨m⟩ ⟨n⟩).right (smk (toK (v : OnePoint _)) (toK (w : OnePoint _))) =
      toK ((Fin.append v w : Fin (m + n) → ℝ) : OnePoint (Fin (m + n) → ℝ)) :=
  rfl

/-- The unit of the sphere monoid is the finite point of `(ℝ⁰)⁺`. -/
theorem sphereMonoid_unit :
    ap sphereMonoid.unit.right s0one =
      toK ((Fin.elim0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) :=
  rfl

/-- The structure map of the prespectrum of a sequence is the given one. -/
theorem structureMap_sequence (P : Seq) (n : ℕ) (x : (P.X n).obj.right)
    (v : OnePoint (Fin 1 → ℝ)) :
    ap (structureMap (𝟭 _) theta P.spectrum n).right (smk x (toK v)) = P.s n (x, v) :=
  P.structureMap_apply n x v

/-- The structure maps of the sphere spectrum juxtapose one coordinate. -/
theorem structureMap_sphere (n : ℕ) (v : Fin n → ℝ) (t : Fin 1 → ℝ) :
    ap (structureMap (𝟭 _) theta (selfSpectrum sphereMonoid) n).right
        (smk (toK (v : OnePoint (Fin n → ℝ))) (toK (t : OnePoint (Fin 1 → ℝ)))) =
      toK ((Fin.append v t : Fin (n + 1) → ℝ) : OnePoint (Fin (n + 1) → ℝ)) :=
  structureMap_eq_σ (selfSpectrum sphereMonoid) n _ _

/-- The unit acts as the identity. -/
theorem action_zero (X : Spectra sphereMonoid) (d : ℕ) (x : (X.space.obj ⟨d⟩).obj.right) :
    ap (X.σ ⟨d⟩ ⟨0⟩).right
      (smk x (toK ((Fin.elim0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) = x :=
  σ_zero X d x

/-- The action of two coordinates is the structure map applied twice; it is constant when the
space between is a point. -/
theorem action_two (X : Spectra sphereMonoid) (d : ℕ) (x : (X.space.obj ⟨d⟩).obj.right)
    (a b : OnePoint (Fin 1 → ℝ)) :
    ap (X.σ ⟨d⟩ ⟨2⟩).right (smk x (toK (appendPt (a, b)))) =
        ap (X.σ ⟨d + 1⟩ ⟨1⟩).right (smk (ap (X.σ ⟨d⟩ ⟨1⟩).right (smk x (toK a))) (toK b)) ∧
      (Subsingleton (X.space.obj ⟨d + 1⟩).obj.right →
        ap (X.σ ⟨d⟩ ⟨2⟩).right (smk x (toK (appendPt (a, b)))) =
          base (X.space.obj ⟨d + 2⟩).obj) := by
  refine ⟨σ_appendPt X d 1 x a b, fun h => ?_⟩
  rw [σ_appendPt X d 1 x a b, h.elim (ap (X.σ ⟨d⟩ ⟨1⟩).right (smk x (toK a)))
    (base (X.space.obj ⟨d + 1⟩).obj)]
  exact (congrArg (ap (X.σ ⟨d + 1⟩ ⟨1⟩).right) (smk_base_left _)).trans (ap_base _)

/-- Spectra over `N` are prespectra: the action is the iterate of the structure maps. -/
theorem action_eq_iterate (X : Spectra sphereMonoid) (d e : ℕ)
    (x : (X.space.obj ⟨d⟩).obj.right) (v : Fin e → ℝ) :
    ap (X.σ ⟨d⟩ ⟨e⟩).right (smk x (toK (v : OnePoint (Fin e → ℝ)))) =
      (underlying X).iter d e v x :=
  ((homToSeq (underlying X) (fun _ => 𝟙 _) fun _ _ _ => rfl).comm ⟨d⟩ ⟨e⟩ x
    (toK (v : OnePoint (Fin e → ℝ)))).symm

/-- A map out of the sphere spectrum is determined by its value at the unit. -/
theorem hom_sphere_ext (Y : Spectra sphereMonoid) (f g : selfSpectrum sphereMonoid ⟶ Y)
    (h : pointMap (f.app.app ⟨0⟩) skyPoint = pointMap (g.app.app ⟨0⟩) skyPoint) :
    f = g := by
  have key : ∀ (φ : selfSpectrum sphereMonoid ⟶ Y) (n : ℕ) (v : Fin n → ℝ),
      pointMap (φ.app.app (⟨0⟩ ⊗ ⟨n⟩)) (ap (sphereMonoid.mul ⟨0⟩ ⟨n⟩).right
          (smk skyPoint (toK (v : OnePoint (Fin n → ℝ))))) =
        ap (Y.σ ⟨0⟩ ⟨n⟩).right (smk (pointMap (φ.app.app ⟨0⟩) skyPoint) (toK (v : OnePoint _))) :=
    fun φ n v => (φ.comm ⟨0⟩ ⟨n⟩ skyPoint (toK (v : OnePoint (Fin n → ℝ)))).symm
  refine Spectra.Hom.ext (NatTrans.ext (funext fun d => ObjectProperty.hom_ext _
    (Under.UnderMorphism.ext (hom_ext' fun a => ?_))))
  obtain ⟨n⟩ := d
  obtain ⟨p, rfl⟩ : ∃ p, toK p = a := ⟨fromK a, rfl⟩
  induction p using OnePoint.rec with
  | infty => exact (ap_base (f.app.app ⟨n⟩).hom).trans (ap_base (g.app.app ⟨n⟩).hom).symm
  | coe v =>
    have ha := sphereMonoid.one_mul ⟨n⟩ (toK (v : OnePoint (Fin n → ℝ)))
    have hnat : ∀ (φ : selfSpectrum sphereMonoid ⟶ Y) (b : (sphereObj (0 + n)).obj.right),
        pointMap (φ.app.app ⟨n⟩)
            (pointMap (sphereMonoid.space.map (λ_ (⟨n⟩ : Discrete ℕ)).hom) b) =
          pointMap (Y.space.map (λ_ (⟨n⟩ : Discrete ℕ)).hom) (pointMap (φ.app.app (⟨0⟩ ⊗ ⟨n⟩)) b) := fun φ b =>
      congrArg (fun u => pointMap u b) (φ.app.naturality (λ_ (⟨n⟩ : Discrete ℕ)).hom)
    change pointMap (f.app.app ⟨n⟩) (toK (v : OnePoint (Fin n → ℝ))) =
      pointMap (g.app.app ⟨n⟩) (toK (v : OnePoint (Fin n → ℝ)))
    refine ((congrArg (pointMap (f.app.app ⟨n⟩)) ha).symm.trans ((hnat f _).trans ?_)).trans
      ((hnat g _).symm.trans (congrArg (pointMap (g.app.app ⟨n⟩)) ha))
    exact congrArg (pointMap (Y.space.map (λ_ (⟨n⟩ : Discrete ℕ)).hom))
      ((key f n v).trans ((congrArg (fun y => ap (Y.σ ⟨0⟩ ⟨n⟩).right (smk y _)) h).trans
        (key g n v).symm))

/-- A natural map of the underlying `D`-spaces need not commute with the actions: the family which
is the identity at level zero and constant above underlies no endomorphism of the sphere spectrum,
as `σ (x ∧ v)` is a finite point when `x` and `v` are. -/
theorem exists_natural_not_hom :
    ∃ τ : (selfSpectrum sphereMonoid).space ⟶ (selfSpectrum sphereMonoid).space,
      ∀ f : selfSpectrum sphereMonoid ⟶ selfSpectrum sphereMonoid, f.app ≠ τ := by
  refine ⟨Discrete.natTrans fun d => match d with
    | ⟨0⟩ => 𝟙 _
    | ⟨_ + 1⟩ => ObjectProperty.homMk (bmk (fun _ => base _) continuous_const rfl), fun f hf => ?_⟩
  have h := f.comm ⟨0⟩ ⟨1⟩ skyPoint
    (toK ((fun _ => (0 : ℝ) : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)))
  rw [hf] at h
  exact coe_ne_infty _ (congrArg (fromK (T := OnePoint (Fin (0 + 1) → ℝ))) h)

/-- The sphere spectrum has exactly two endomorphisms, the identity and the constant map, one
for each point of `S⁰`. -/
theorem hom_sphere_self (f : selfSpectrum sphereMonoid ⟶ selfSpectrum sphereMonoid) :
    (f = 𝟙 _ ∨ f = zeroMap _ _) ∧
      𝟙 (selfSpectrum sphereMonoid) ≠ zeroMap (selfSpectrum sphereMonoid) _ := by
  refine ⟨?_, fun e => infty_ne_coe (Fin.elim0 : Fin 0 → ℝ) (congrArg
    (fromK (T := OnePoint (Fin 0 → ℝ))) (congrArg (fun φ : selfSpectrum sphereMonoid ⟶
      selfSpectrum sphereMonoid => pointMap (φ.app.app ⟨0⟩) skyPoint) e)).symm⟩
  obtain ⟨p, hp⟩ : ∃ p, toK p = pointMap (f.app.app ⟨0⟩) skyPoint := ⟨fromK _, rfl⟩
  induction p using OnePoint.rec with
  | infty => exact Or.inr (hom_sphere_ext _ _ _ hp.symm)
  | coe v =>
    obtain rfl : v = Fin.elim0 := Subsingleton.elim _ _
    exact Or.inl (hom_sphere_ext _ _ _ hp.symm)

/-- Maps of spectra commute with the structure maps of the underlying prespectra. -/
theorem hom_adjoint {X Y : Spectra sphereMonoid} (f : X ⟶ Y) (n : ℕ)
    (x : (X.space.obj ⟨n⟩).obj.right) (v : OnePoint (Fin 1 → ℝ)) :
    (adjointStructureMap (𝟭 _) theta Y n (pointMap (f.app.app ⟨n⟩) x)).1 v =
      pointMap (f.app.app ⟨n + 1⟩) ((adjointStructureMap (𝟭 _) theta X n x).1 v) :=
  adjoint_natural f n x v

/-- A prespectrum is an Ω-spectrum exactly when the adjoints of its structure maps are weak
homotopy equivalences. -/
theorem isOmegaSpectrum_sequence_iff (P : Seq) :
    IsOmegaSpectrum (𝟭 _) theta P.spectrum ↔
      ∀ (n : ℕ) (φ : C((P.X n).obj.right, Loops (𝟭 _) P.spectrum (n + 1))),
        (∀ x v, (φ x).1 v = P.s n (x, v)) → φ.IsWeakHomotopyEquiv := by
  constructor
  · intro h n φ hφ
    rw [show φ = adjointStructureMap (𝟭 _) theta P.spectrum n from
      ContinuousMap.ext fun x => Subtype.ext (ContinuousMap.ext fun v =>
        (hφ x v).trans (P.adjointStructureMap_apply n x v).symm)]
    exact h n
  · exact fun h n => h n _ (P.adjointStructureMap_apply n)

/-- The spectrification of the sphere prespectrum is an Ω-spectrum with a zeroth space that is
not path connected. -/
theorem exists_nonzero_omega :
    ∃ (E : Spectra sphereMonoid) (x : (level (𝟭 _) E 0).obj.right),
      IsOmegaSpectrum (𝟭 _) theta E ∧ ¬ Joined (base (level (𝟭 _) E 0).obj) x :=
  ⟨Spectrification.E, Spectrification.unitPoint, Spectrification.isOmegaSpectrum,
    Spectrification.not_joined⟩

/-- `S⁰` at level zero with points above is a prespectrum whose adjoint structure maps are weak
equivalences from level one on, and it is not an Ω-spectrum. -/
theorem exists_positive_not_omega :
    ∃ X : Spectra sphereMonoid,
      (∀ n, (adjointStructureMap (𝟭 _) theta X (n + 1)).IsWeakHomotopyEquiv) ∧
        ¬ IsOmegaSpectrum (𝟭 _) theta X := by
  refine ⟨skySeq.spectrum, fun n => ?_, fun h => not_joined_skyPoint ?_⟩
  · have : Subsingleton (level (𝟭 _) skySeq.spectrum (n + 1)).obj.right := subsingleton_skyObj n
    have : Subsingleton (Loops (𝟭 _) skySeq.spectrum (n + 1 + 1)) :=
      ⟨fun φ ψ => Subtype.ext (ContinuousMap.ext fun _ => (subsingleton_skyObj (n + 1)).elim _ _)⟩
    exact isWeakHomotopyEquiv_of_subsingleton _ (base _)
  · have he : adjointStructureMap (𝟭 _) theta skySeq.spectrum 0 (base (skyObj 0).obj) =
        adjointStructureMap (𝟭 _) theta skySeq.spectrum 0 skyPoint :=
      Subtype.ext (ContinuousMap.ext fun _ => (subsingleton_skyObj 0).elim _ _)
    exact (h 0).joined_of_joined_apply (he ▸ Joined.refl _)

/-- `S⁰` at level one with points elsewhere has a weak equivalence as adjoint structure map at
level zero, as based loops in `S⁰` are constant, and it is not an Ω-spectrum: levels above zero
count. -/
theorem exists_zero_not_omega :
    ∃ X : Spectra sphereMonoid,
      (adjointStructureMap (𝟭 _) theta X 0).IsWeakHomotopyEquiv ∧
        ¬ IsOmegaSpectrum (𝟭 _) theta X := by
  let P : Seq :=
    { X := fun
        | 1 => sphereObj 0
        | _ => pointObj
      s := fun n => ContinuousMap.const _ (base _)
      s_base := fun _ _ => rfl
      s_infty := fun _ _ => rfl }
  have hpt : ∀ n, n ≠ 1 → Subsingleton (level (𝟭 _) P.spectrum n).obj.right := by
    rintro (_ | _ | n) hn
    exacts [subsingleton_pointObj, absurd rfl hn, subsingleton_pointObj]
  refine ⟨P.spectrum, ?_, fun h => not_joined_skyPoint ?_⟩
  · have : Subsingleton (level (𝟭 _) P.spectrum 0).obj.right := hpt 0 zero_ne_one
    have : Subsingleton (Loops (𝟭 _) P.spectrum (0 + 1)) := ⟨fun φ ψ => by
      have : DiscreteTopology (OnePoint (Fin 0 → ℝ)) := discreteTopology_of_subsingleton
      have hc : ∀ χ : Loops (𝟭 _) P.spectrum (0 + 1), ∀ v,
          fromK (T := OnePoint (Fin 0 → ℝ)) (χ.1 v) = ∞ := fun χ v =>
        (PreconnectedSpace.constant (inferInstanceAs (PreconnectedSpace (OnePoint (Fin 1 → ℝ))))
          ((kifyCounit (OnePoint (Fin 0 → ℝ))).continuous.comp χ.1.continuous)
          (x := v) (y := ∞)).trans (congrArg (fromK (T := OnePoint (Fin 0 → ℝ))) χ.2)
      exact Subtype.ext (ContinuousMap.ext fun v =>
        (WithGeneratedByTopology.equiv (X := KTest.{0}) (Y := OnePoint (Fin 0 → ℝ))).injective
          ((hc φ v).trans (hc ψ v).symm))⟩
    exact isWeakHomotopyEquiv_of_subsingleton _ (base _)
  · have : Subsingleton (level (𝟭 _) P.spectrum 2).obj.right := hpt 2 (by decide)
    have he : adjointStructureMap (𝟭 _) theta P.spectrum 1 (base (skyObj 0).obj) =
        adjointStructureMap (𝟭 _) theta P.spectrum 1 skyPoint :=
      Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
    exact (h 1).joined_of_joined_apply (he ▸ Joined.refl _)

/-- Loops are based: `S⁰` at level one has two points and one loop, the constant one at the
basepoint. -/
theorem exists_loops_subsingleton :
    ∃ (D : Type) (_ : Category.{0} D) (_ : ∀ d e : D, TopologicalSpace (d ⟶ e))
      (_ : MonoidalCategory D) (S : DMonoid D) (ι : Discrete ℕ ⥤ D) (X : Spectra S),
      ¬ Subsingleton (level ι X 1).obj.right ∧ Subsingleton (Loops ι X 1) := by
  let P : Seq :=
    { X := fun
        | 1 => sphereObj 0
        | _ => pointObj
      s := fun n => ContinuousMap.const _ (base _)
      s_base := fun _ _ => rfl
      s_infty := fun _ _ => rfl }
  refine ⟨_, inferInstance, homTopology, inferInstance, sphereMonoid, 𝟭 _, P.spectrum, fun h =>
    infty_ne_coe (Fin.elim0 : Fin 0 → ℝ) (congrArg (fromK (T := OnePoint (Fin 0 → ℝ)))
      (h.elim (toK (∞ : OnePoint (Fin 0 → ℝ)))
        (toK ((Fin.elim0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))))), ⟨fun φ ψ => ?_⟩⟩
  have : DiscreteTopology (OnePoint (Fin 0 → ℝ)) := discreteTopology_of_subsingleton
  have hc : ∀ χ : Loops (𝟭 _) P.spectrum 1, ∀ v,
      fromK (T := OnePoint (Fin 0 → ℝ)) (χ.1 v) = ∞ := fun χ v =>
    (PreconnectedSpace.constant (inferInstanceAs (PreconnectedSpace (OnePoint (Fin 1 → ℝ))))
      ((kifyCounit (OnePoint (Fin 0 → ℝ))).continuous.comp χ.1.continuous)
      (x := v) (y := ∞)).trans (congrArg (fromK (T := OnePoint (Fin 0 → ℝ))) χ.2)
  exact Subtype.ext (ContinuousMap.ext fun v =>
    (WithGeneratedByTopology.equiv (X := KTest.{0}) (Y := OnePoint (Fin 0 → ℝ))).injective
      ((hc φ v).trans (hc ψ v).symm))

/-- For some domain category the Ω-spectrum condition at level zero does not give an
Ω-spectrum. -/
theorem exists_domain_zero_not_omega :
    ∃ (D : Type) (_ : Category.{0} D) (_ : ∀ d e : D, TopologicalSpace (d ⟶ e))
      (_ : MonoidalCategory D) (S : DMonoid D) (ι : Discrete ℕ ⥤ D) (_ : ι.Monoidal)
      (θ : S.space.obj (ι.obj ⟨1⟩) ≅ circle) (X : Spectra S),
      (adjointStructureMap ι θ X 0).IsWeakHomotopyEquiv ∧ ¬ IsOmegaSpectrum ι θ X :=
  let ⟨X, h⟩ := exists_zero_not_omega
  ⟨_, inferInstance, homTopology, inferInstance, sphereMonoid, 𝟭 _, inferInstance, theta, X, h⟩

/-- An Ω-spectrum property descends along level equivalences. -/
theorem isOmegaSpectrum_of_levelEquivalence {X Y : Spectra sphereMonoid} (f : X ⟶ Y)
    (hf : levelEquivalences (𝟭 _) f) (hY : IsOmegaSpectrum (𝟭 _) theta Y) :
    IsOmegaSpectrum (𝟭 _) theta X := fun n => by
  refine isWeakHomotopyEquiv_of_comp_left
    (g := loopsPostcomp (levelMap (𝟭 _) f (n + 1)) (ap_base (f.app.app ⟨n + 1⟩).hom))
    (isWeakHomotopyEquiv_loopsPostcomp (hf (n + 1)) _) ?_
  rw [show (loopsPostcomp (levelMap (𝟭 _) f (n + 1)) (ap_base (f.app.app ⟨n + 1⟩).hom)).comp
      (adjointStructureMap (𝟭 _) theta X n) =
      (adjointStructureMap (𝟭 _) theta Y n).comp (levelMap (𝟭 _) f n) from
    ContinuousMap.ext fun x => Subtype.ext (ContinuousMap.ext fun v =>
      (adjoint_natural f n x v).symm)]
  exact isWeakHomotopyEquiv_comp (hY n) (hf n)

/-- The map from `S⁰` at level zero with points above to the point spectrum is a stable
equivalence and not a level equivalence. -/
theorem exists_stable_not_level :
    ∃ (X Y : Spectra sphereMonoid) (f : X ⟶ Y),
      IsStableEquivalence (𝟭 _) theta f ∧ ¬ levelEquivalences (𝟭 _) f := by
  refine ⟨skySeq.spectrum, pointSpectrum sphereMonoid, zeroMap _ _, fun E hE => ?_, fun h => ?_⟩
  · have := subsingleton_levelHom_omega subsingleton_skyObj hE
    have := subsingleton_levelHom_from (S := sphereMonoid) (𝟭 (Discrete ℕ))
      (Z := pointSpectrum sphereMonoid) (fun _ => subsingleton_pointObj) E
    exact ⟨fun u v _ => Subsingleton.elim u v,
      fun u => ⟨(levelEquivalences (S := sphereMonoid) (𝟭 (Discrete ℕ))).Q.map (zeroMap _ _),
        Subsingleton.elim _ _⟩⟩
  · exact not_joined_skyPoint ((h 0).joined_of_joined_apply
      (x := base (skyObj 0).obj) (y := skyPoint) (Joined.refl _))

/-- Neither map between the point spectrum and the spectrified sphere is a stable
equivalence. -/
theorem exists_not_stable :
    ∃ E : Spectra sphereMonoid,
      (∀ f : pointSpectrum sphereMonoid ⟶ E, ¬ IsStableEquivalence (𝟭 _) theta f) ∧
        ∀ f : E ⟶ pointSpectrum sphereMonoid, ¬ IsStableEquivalence (𝟭 _) theta f := by
  have h := not_isStableEquivalence_zeroMap (𝟭 _) theta Spectrification.isOmegaSpectrum 0
    Spectrification.unitPoint Spectrification.not_joined
  refine ⟨Spectrification.E, fun f => ?_, fun f => ?_⟩
  · rw [show f = zeroMap _ _ from (Category.id_comp f).symm.trans
      ((congrArg (· ≫ f) (id_eq_zeroMap fun _ => subsingleton_pointObj)).trans
        (zeroMap_comp _ f))]
    exact h.1
  · rw [show f = zeroMap _ _ from (Category.comp_id f).symm.trans
      ((congrArg (f ≫ ·) (id_eq_zeroMap fun _ => subsingleton_pointObj)).trans
        (comp_zeroMap f _))]
    exact h.2

/-- An Ω-spectrum has more than one endomorphism class in the level homotopy category. -/
theorem exists_two_classes :
    ∃ E : Spectra sphereMonoid, IsOmegaSpectrum (𝟭 _) theta E ∧
      ¬ Subsingleton (levelHom (𝟭 (Discrete ℕ)) E E) :=
  ⟨Spectrification.E, Spectrification.isOmegaSpectrum, fun h =>
    Q_zeroMap_ne_id (𝟭 (Discrete ℕ)) 0 Spectrification.unitPoint Spectrification.not_joined
      (h.elim _ _)⟩

/-- An Ω-spectrum need not have adjoint structure maps that are injective: the interval at level
zero with points above is one, and both ends of the interval go to the one loop in a point. -/
theorem exists_domain_omega_not_injective :
    ∃ (D : Type) (_ : Category.{0} D) (_ : ∀ d e : D, TopologicalSpace (d ⟶ e))
      (_ : MonoidalCategory D) (S : DMonoid D) (ι : Discrete ℕ ⥤ D) (_ : ι.Monoidal)
      (θ : S.space.obj (ι.obj ⟨1⟩) ≅ circle) (X : Spectra S),
      IsOmegaSpectrum ι θ X ∧ ¬ Function.Injective (adjointStructureMap ι θ X 0) := by
  refine ⟨_, inferInstance, homTopology, inferInstance, sphereMonoid, 𝟭 _, inferInstance, theta,
    levelZero KTopStar.interval, isOmegaSpectrum_of_levelEquivalence (zeroMap _ _) (fun n => ?_)
      (isOmegaSpectrum_pointSpectrum _ _), fun h => ?_⟩
  · have : Subsingleton (level (𝟭 _) (pointSpectrum sphereMonoid) n).obj.right :=
      subsingleton_pointObj
    have : ContractibleSpace (level (𝟭 _) (levelZero KTopStar.interval) n).obj.right := by
      cases n with
      | zero =>
        have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
        exact Homeomorph.ulift.contractibleSpace
      | succ n =>
        have : Subsingleton (level (𝟭 _) (levelZero KTopStar.interval) (n + 1)).obj.right :=
          subsingleton_pointObj
        have : Unique (level (𝟭 _) (levelZero KTopStar.interval) (n + 1)).obj.right :=
          uniqueOfSubsingleton (base _)
        infer_instance
    have : Unique (level (𝟭 _) (pointSpectrum sphereMonoid) n).obj.right :=
      uniqueOfSubsingleton (base _)
    exact ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace _
  · have : Subsingleton (level (𝟭 _) (levelZero KTopStar.interval) (0 + 1)).obj.right :=
      subsingleton_pointObj
    have h01 := h (a₁ := ULift.up 0) (a₂ := ULift.up 1)
      (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))
    exact zero_ne_one (congrArg ULift.down h01)

/-- For some domain category a stable equivalence is not a level equivalence. -/
theorem exists_domain_stable_not_level :
    ∃ (D : Type) (_ : Category.{0} D) (_ : ∀ d e : D, TopologicalSpace (d ⟶ e))
      (_ : MonoidalCategory D) (S : DMonoid D) (ι : Discrete ℕ ⥤ D) (_ : ι.Monoidal)
      (θ : S.space.obj (ι.obj ⟨1⟩) ≅ circle) (X Y : Spectra S) (f : X ⟶ Y),
      IsStableEquivalence ι θ f ∧ ¬ levelEquivalences ι f :=
  let ⟨X, Y, f, h⟩ := exists_stable_not_level
  ⟨_, inferInstance, homTopology, inferInstance, sphereMonoid, 𝟭 _, inferInstance, theta, X, Y, f,
    h⟩

/-- For some domain category an Ω-spectrum condition from level one on does not give an
Ω-spectrum. -/
theorem exists_domain_positive_not_omega :
    ∃ (D : Type) (_ : Category.{0} D) (_ : ∀ d e : D, TopologicalSpace (d ⟶ e))
      (_ : MonoidalCategory D) (S : DMonoid D) (ι : Discrete ℕ ⥤ D) (_ : ι.Monoidal)
      (θ : S.space.obj (ι.obj ⟨1⟩) ≅ circle) (X : Spectra S),
      (∀ n, (adjointStructureMap ι θ X (n + 1)).IsWeakHomotopyEquiv) ∧ ¬ IsOmegaSpectrum ι θ X :=
  let ⟨X, h⟩ := exists_positive_not_omega
  ⟨_, inferInstance, homTopology, inferInstance, sphereMonoid, 𝟭 _, inferInstance, theta, X, h⟩

/-- Injectivity of precomposition alone does not make a stable equivalence: some map with at most
one class out of its target is not one. -/
theorem exists_domain_injective_not_stable :
    ∃ (D : Type) (_ : Category.{0} D) (_ : ∀ d e : D, TopologicalSpace (d ⟶ e))
      (_ : MonoidalCategory D) (S : DMonoid D) (ι : Discrete ℕ ⥤ D) (_ : ι.Monoidal)
      (θ : S.space.obj (ι.obj ⟨1⟩) ≅ circle) (X Y : Spectra S) (f : X ⟶ Y),
      (∀ E, Subsingleton (levelHom ι Y E)) ∧ ¬ IsStableEquivalence ι θ f :=
  let ⟨E, _, h⟩ := exists_not_stable
  ⟨_, inferInstance, homTopology, inferInstance, sphereMonoid, 𝟭 _, inferInstance, theta, E,
    pointSpectrum sphereMonoid, zeroMap _ _,
    subsingleton_levelHom_from (S := sphereMonoid) (𝟭 (Discrete ℕ))
      (fun _ => subsingleton_pointObj), h _⟩

/-- Surjectivity of precomposition alone does not make a stable equivalence: some map with one
class out of its source is not one. -/
theorem exists_domain_surjective_not_stable :
    ∃ (D : Type) (_ : Category.{0} D) (_ : ∀ d e : D, TopologicalSpace (d ⟶ e))
      (_ : MonoidalCategory D) (S : DMonoid D) (ι : Discrete ℕ ⥤ D) (_ : ι.Monoidal)
      (θ : S.space.obj (ι.obj ⟨1⟩) ≅ circle) (X Y : Spectra S) (f : X ⟶ Y),
      (∀ E, Subsingleton (levelHom ι X E) ∧ Nonempty (levelHom ι Y E)) ∧
        ¬ IsStableEquivalence ι θ f :=
  let ⟨E, h, _⟩ := exists_not_stable
  ⟨_, inferInstance, homTopology, inferInstance, sphereMonoid, 𝟭 _, inferInstance, theta,
    pointSpectrum sphereMonoid, E, zeroMap _ _,
    fun F => ⟨subsingleton_levelHom_from (S := sphereMonoid) (𝟭 (Discrete ℕ))
      (fun _ => subsingleton_pointObj) F,
      ⟨(levelEquivalences (S := sphereMonoid) (𝟭 (Discrete ℕ))).Q.map (zeroMap _ F)⟩⟩, h _⟩

/-- A stable equivalence need not be bijective on classes of maps to every spectrum. -/
theorem exists_domain_stable_not_bijective :
    ∃ (D : Type) (_ : Category.{0} D) (_ : ∀ d e : D, TopologicalSpace (d ⟶ e))
      (_ : MonoidalCategory D) (S : DMonoid D) (ι : Discrete ℕ ⥤ D) (_ : ι.Monoidal)
      (θ : S.space.obj (ι.obj ⟨1⟩) ≅ circle) (X Y : Spectra S) (f : X ⟶ Y),
      IsStableEquivalence ι θ f ∧ ∃ E : Spectra S, ¬ Function.Bijective
        fun g : levelHom ι Y E => (levelEquivalences (S := S) ι).Q.map f ≫ g := by
  refine ⟨_, inferInstance, homTopology, inferInstance, sphereMonoid, 𝟭 _, inferInstance, theta,
    skySeq.spectrum, pointSpectrum sphereMonoid, zeroMap _ _, fun E hE => ?_, skySeq.spectrum,
    fun h => ?_⟩
  · have := subsingleton_levelHom_omega subsingleton_skyObj hE
    have := subsingleton_levelHom_from (S := sphereMonoid) (𝟭 (Discrete ℕ))
      (Z := pointSpectrum sphereMonoid) (fun _ => subsingleton_pointObj) E
    exact ⟨fun u v _ => Subsingleton.elim u v,
      fun u => ⟨(levelEquivalences (S := sphereMonoid) (𝟭 (Discrete ℕ))).Q.map (zeroMap _ _),
        Subsingleton.elim _ _⟩⟩
  · obtain ⟨g, hg⟩ := h.2 (𝟙 _)
    have := subsingleton_levelHom_from (S := sphereMonoid) (𝟭 (Discrete ℕ))
      (Z := pointSpectrum sphereMonoid) (fun _ => subsingleton_pointObj) skySeq.spectrum
    refine Q_zeroMap_ne_id (S := sphereMonoid) (𝟭 (Discrete ℕ)) 0 skyPoint not_joined_skyPoint
      (Eq.trans ?_ hg)
    rw [← zeroMap_comp skySeq.spectrum (zeroMap (pointSpectrum sphereMonoid) skySeq.spectrum),
      Functor.map_comp]
    exact congrArg₂ (· ≫ ·) rfl (Subsingleton.elim _ _)

/-- Level zero is tested: `S⁰` at level zero with points above maps to the point by weak homotopy
equivalences in every positive level, and this is not a level equivalence. -/
theorem exists_positive_not_level :
    ∃ (D : Type) (_ : Category.{0} D) (_ : ∀ d e : D, TopologicalSpace (d ⟶ e))
      (_ : MonoidalCategory D) (S : DMonoid D) (ι : Discrete ℕ ⥤ D) (X Y : Spectra S)
      (f : X ⟶ Y),
      (∀ n : ℕ, (levelMap ι f (n + 1)).IsWeakHomotopyEquiv) ∧ ¬ levelEquivalences ι f :=
  ⟨_, inferInstance, homTopology, inferInstance, sphereMonoid, 𝟭 _,
    levelZero (skyObj 0), levelZero pointObj, zeroMap _ _,
    fun _ => isWeakHomotopyEquiv_id (X := pointObj.obj.right), fun h => not_joined_skyPoint
      ((h 0).joined_of_joined_apply (x := base (skyObj 0).obj) (y := skyPoint) (Joined.refl _))⟩

/-- Homotopic maps are identified: the interval at level zero has distinct endomorphisms and one
endomorphism class. -/
theorem exists_levelHom_identifies :
    ∃ (D : Type) (_ : Category.{0} D) (_ : ∀ d e : D, TopologicalSpace (d ⟶ e))
      (_ : MonoidalCategory D) (S : DMonoid D) (ι : Discrete ℕ ⥤ D) (X : Spectra S)
      (g h : X ⟶ X), g ≠ h ∧ Subsingleton (levelHom ι X X) := by
  refine ⟨_, inferInstance, homTopology, inferInstance, sphereMonoid, 𝟭 _,
    levelZero KTopStar.interval, 𝟙 _, zeroMap _ _, fun e => ?_, ?_⟩
  · have h := congrArg (fun φ : levelZero KTopStar.interval ⟶ levelZero KTopStar.interval =>
      pointMap (φ.app.app ⟨0⟩) (ULift.up 1)) e
    exact zero_ne_one (congrArg ULift.down h).symm
  · let f := levelZeroMap KTopStar.intervalBase.{0}
    have hf : levelEquivalences (𝟭 (Discrete ℕ)) f := fun n => match n with
      | 0 => KTopStar.weakHomotopyEquivalences_intervalBase
      | _ + 1 => isWeakHomotopyEquiv_id
    have := MorphismProperty.Q_inverts (levelEquivalences (𝟭 (Discrete ℕ))) f hf
    have := subsingleton_levelHom_from (S := sphereMonoid) (𝟭 (Discrete ℕ))
      (Z := levelZero KTopStar.point.{0}) (fun d => ?_) (levelZero KTopStar.interval)
    · exact ⟨fun u v => (cancel_epi
        ((levelEquivalences (𝟭 (Discrete ℕ))).Q.map f)).1 (Subsingleton.elim _ _)⟩
    · obtain ⟨_ | k⟩ := d
      · exact inferInstanceAs (Subsingleton KTopStar.point.{0}.obj.right)
      · exact subsingleton_pointObj

end Prespectra

end DiagramSpectraSanity

end
