/-
Reversed components and the shells of gl₂ Khovanov–Rozansky homology.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Recolour
import Canon.Lemmas.BarNatan.Flip.ShiftPart
import Canon.Lemmas.Lasagna.ShellLaw

/-!
# Reversed components in `gl₂` Khovanov–Rozansky homology

Reversing components of a drawn link moves the homology of its mirror in the bidegree by
`(-d, d)`, where `d` is the change of the number of negative crossings.  The isomorphisms commute,
up to one sign for each cobordism, with the shells of cobordisms that have the same points.

## Main results

* `Lasagna.DrawnRecord.map_flipEquiv_khRTwoPart`: the parts correspond.
* `Lasagna.Theory.IsKhRTwo.exists_flipEquivs`: the isomorphisms and the squares.
-/

noncomputable section

open CategoryTheory BarNatan
open scoped Manifold TensorProduct DirectSum

namespace Lasagna

/-- The bidegree after the number of negative crossings of the record has changed by `d`. -/
def flipDegree (d : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  p + (-d, d)

namespace DrawnRecord

variable (X : DrawnRecord) (a : Fin X.frame.n → Bool) (so : StateOrders)
  (k : Type) [CommRing k]

/-- The homology in degree `h` of the record over `k` and that of the flipped record in the
moved degree. -/
def flipEquiv (h : ℤ) :
    (k ⊗[ℤ] khTotal so X.diagram h) ≃ₗ[k]
      k ⊗[ℤ] khTotal so (X.flipRecord a).diagram (h + -X.flipShift a) :=
  LinearEquiv.ofLinearMap ((X.flipIso a so _ h (by omega)).inv.hom.baseChange k)
    ((X.flipIso a so _ h (by omega)).hom.hom.baseChange k)
    (by
      rw [← LinearMap.baseChange_comp, ← ModuleCat.hom_comp, Iso.hom_inv_id, ModuleCat.hom_id,
        LinearMap.baseChange_id])
    (by
      rw [← LinearMap.baseChange_comp, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
        LinearMap.baseChange_id])

/-- Pushing a submodule forward commutes with extending the scalars. -/
theorem map_baseChange_baseChange {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℤ M]
    [Module ℤ N] (f : M →ₗ[ℤ] N) (P : Submodule ℤ M) :
    (P.baseChange k).map (f.baseChange k) = (P.map f).baseChange k := by
  rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, Submodule.map_span]
  refine congrArg (Submodule.span k) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hz, (LinearMap.baseChange_tmul _ _ _).symm⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, LinearMap.baseChange_tmul _ _ _⟩

/-- The isomorphism of homologies carries the parts onto the parts. -/
theorem map_flipIso_inv_khPart (r r' j j' : ℤ) (hr : X.flipShift a + r = r')
    (hj : j' = j + 3 * X.flipShift a) :
    (khPart so X.diagram r' j').map (X.flipIso a so r r' hr).inv.hom =
      khPart so (X.flipRecord a).diagram r j := by
  have key : (khPart so (X.flipRecord a).diagram r j).map (X.flipIso a so r r' hr).hom.hom =
      khPart so X.diagram r' j' :=
    hj ▸ OrientedTangleDiagram.map_flipHomologyIso_khovanovHomologyPart (X.flipOf a)
      (so (X.flipRecord a).diagram) (so X.diagram) (k := X.flipShift a) (add_sub_cancel _ _).symm
      r r' hr j
  have h : ∀ z, (X.flipIso a so r r' hr).inv.hom ((X.flipIso a so r r' hr).hom.hom z) = z :=
    fun z => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (X.flipIso a so r r' hr).hom_inv_id) z
  rw [← key]
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact (h w).symm ▸ hw
  · exact fun hz => ⟨_, ⟨z, hz, rfl⟩, h z⟩

/-- **The parts correspond** with the bidegree moved by the shift. -/
theorem map_flipEquiv_khRTwoPart (p : ℤ × ℤ) :
    ((khRTwoPart so X.diagram p).baseChange k).map (X.flipEquiv a so k p.1).toLinearMap =
      (khRTwoPart so (X.flipRecord a).diagram (flipDegree (X.flipShift a) p)).baseChange k := by
  refine (map_baseChange_baseChange k _ _).trans (congrArg (Submodule.baseChange k)
    (X.map_flipIso_inv_khPart a so _ _ _ _ _ ?_))
  have hneg : ((X.flipRecord a).diagram.numNegative : ℤ) =
      X.diagram.numNegative + X.flipShift a := (add_sub_cancel _ _).symm
  have h₁ := (X.flipRecord a).diagram.numPositive_add_numNegative
  have h₂ := X.diagram.numPositive_add_numNegative
  have h₃ : (X.flipRecord a).diagram.numCrossings = X.diagram.numCrossings := rfl
  show -p.2 - ((X.diagram.numNegative : ℤ) - X.diagram.numPositive) =
    -(p.2 + X.flipShift a) - (((X.flipRecord a).diagram.numNegative : ℤ) -
      (X.flipRecord a).diagram.numPositive) + 3 * X.flipShift a
  omega

/-- The isomorphism of the parts. -/
def flipPart (p : ℤ × ℤ) : ((khRTwoPart so X.diagram p).baseChange k) ≃ₗ[k]
    ((khRTwoPart so (X.flipRecord a).diagram (flipDegree (X.flipShift a) p)).baseChange k) :=
  LinearEquiv.ofSubmodules (X.flipEquiv a so k p.1) _ _ (X.map_flipEquiv_khRTwoPart a so k p)

/-- The isomorphism of the parts is that of the homologies. -/
theorem coe_flipPart (p : ℤ × ℤ) (x : (khRTwoPart so X.diagram p).baseChange k) :
    (X.flipPart a so k p x).val = X.flipEquiv a so k p.1 x.val :=
  LinearEquiv.ofSubmodules_apply _ _ _

variable {X} {a} {so} {k}

/-- The sum of the isomorphisms over all degrees. -/
def flipSum (X : DrawnRecord) (a : Fin X.frame.n → Bool) (so : StateOrders) (k : Type)
    [CommRing k] : (⨁ h, k ⊗[ℤ] khTotal so X.diagram h) →ₗ[k]
      ⨁ h, k ⊗[ℤ] khTotal so (X.flipRecord a).diagram h :=
  DirectSum.toModule k ℤ _ fun h =>
    (DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so (X.flipRecord a).diagram h) _).comp
      (X.flipEquiv a so k h).toLinearMap

variable {Y : DrawnRecord} {b : Fin Y.frame.n → Bool}

/-- **Movies of cobordisms with the same points** commute with the flips up to one sign. -/
theorem exists_sign_flipped_movies (S : Knot.LinkCobordism X.link Y.link)
    (S' : Knot.LinkCobordism (X.flipRecord a).link (Y.flipRecord b).link)
    (hcar : S'.carrier = S.carrier) {m : Movie X.diagram Y.diagram}
    {m' : Movie (X.flipRecord a).diagram (Y.flipRecord b).diagram}
    {J J' : List (Σ Z : Σ P : _root_.Diagram.PD, P.Orientation, Knot.Frame Z)}
    (hm : m.toKnot.Represents X.frame J Y.frame S)
    (hm' : m'.toKnot.Represents (X.flipRecord a).frame J' (Y.flipRecord b).frame S') :
    X.flipShift a = Y.flipShift b ∧ ∃ c : ℤˣ, ∀ r r' (hX : X.flipShift a + r = r')
      (hY : Y.flipShift b + r = r'), (X.flipIso a so r r' hX).inv ≫ m'.homologyMap khFunctor so r =
        (c : ℤ) • (m.homologyMap khFunctor so r' ≫ (Y.flipIso b so r r' hY).inv) := by
  obtain ⟨hd, ε, hε⟩ := isFlipBlind (so := so) S a b S' hcar
  obtain ⟨δ, hδ⟩ := exists_sign_khMap (so := so) (X := X) (Y := Y) hm (.refl _)
  obtain ⟨δ', hδ'⟩ := exists_sign_khMap (so := so) (X := X.flipRecord a) (Y := Y.flipRecord b)
    hm' (.refl _)
  refine ⟨hd, δ' * ε * δ, fun r r' hX hY => ?_⟩
  have h := hε r r' hX hY
  rw [hδ', hδ, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul] at h
  have h' := congrArg ((δ' : ℤ) • ·) h
  simp only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at h'
  rw [Iso.inv_comp_eq, Preadditive.comp_zsmul, ← Category.assoc, ← Preadditive.zsmul_comp,
    Iso.eq_comp_inv, Units.val_mul, Units.val_mul, mul_assoc]
  simpa only [Units.val_mul] using h'

/-- The sums of the flips commute with such movies up to one sign. -/
theorem exists_sign_flipSum_movies (S : Knot.LinkCobordism X.link Y.link)
    (S' : Knot.LinkCobordism (X.flipRecord a).link (Y.flipRecord b).link)
    (hcar : S'.carrier = S.carrier) {m : Movie X.diagram Y.diagram}
    {m' : Movie (X.flipRecord a).diagram (Y.flipRecord b).diagram}
    {J J' : List (Σ Z : Σ P : _root_.Diagram.PD, P.Orientation, Knot.Frame Z)}
    (hm : m.toKnot.Represents X.frame J Y.frame S)
    (hm' : m'.toKnot.Represents (X.flipRecord a).frame J' (Y.flipRecord b).frame S') :
    X.flipShift a = Y.flipShift b ∧ ∃ c : k, (c = 1 ∨ c = -1) ∧
      ∀ h (z : k ⊗[ℤ] khTotal so X.diagram h),
        DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so (Y.flipRecord b).diagram h)
            (h + -X.flipShift a)
            ((m'.homologyMap khFunctor so (h + -X.flipShift a)).hom.baseChange k
              (X.flipEquiv a so k h z)) =
          c • Y.flipSum b so k (DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so Y.diagram h) h
            ((m.homologyMap khFunctor so h).hom.baseChange k z)) := by
  obtain ⟨hd, c, hc⟩ := exists_sign_flipped_movies (so := so) S S' hcar hm hm'
  refine ⟨hd, ((c : ℤ) : k), ?_, fun h z => ?_⟩
  · rcases Int.units_eq_one_or c with rfl | rfl <;> simp
  rw [flipSum, DirectSum.toModule_lof, LinearMap.comp_apply]
  have main : (m'.homologyMap khFunctor so (h + -X.flipShift a)).hom.baseChange k
      (X.flipEquiv a so k h z) = ((c : ℤ) : k) •
        (Y.flipIso b so (h + -X.flipShift a) h (by omega)).inv.hom.baseChange k
          ((m.homologyMap khFunctor so h).hom.baseChange k z) := by
    have e : ∀ {M₁ M₂ M₃ : ModuleCat.{0} ℤ} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (w : k ⊗[ℤ] M₁),
        g.hom.baseChange k (f.hom.baseChange k w) = (f ≫ g).hom.baseChange k w := fun f g w =>
      (LinearMap.congr_fun (LinearMap.baseChange_comp _ _) w).symm
    refine (e _ _ z).trans ?_
    rw [e, hc _ _ (by omega) (by omega), ModuleCat.hom_zsmul]
    generalize (m.homologyMap khFunctor so h ≫ _).hom = f
    exact (LinearMap.congr_fun (map_zsmul (AddMonoidHom.mk'
      (fun f : khTotal so X.diagram h →ₗ[ℤ] khTotal so (Y.flipRecord b).diagram
        (h + -X.flipShift a) => f.baseChange k) LinearMap.baseChange_add) (c : ℤ) f) z).trans
      (Int.cast_smul_eq_zsmul k _ _).symm
  rw [main, map_smul]
  refine congrArg (fun v => ((c : ℤ) : k) • v) ?_
  have cast : ∀ (d₁ d₂ : ℤ) (h₁ : Y.flipShift b + (h + -d₁) = h)
      (h₂ : Y.flipShift b + (h + -d₂) = h) (w : k ⊗[ℤ] khTotal so Y.diagram h), d₁ = d₂ →
      DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so (Y.flipRecord b).diagram h) (h + -d₁)
          ((Y.flipIso b so (h + -d₁) h h₁).inv.hom.baseChange k w) =
        DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so (Y.flipRecord b).diagram h) (h + -d₂)
          ((Y.flipIso b so (h + -d₂) h h₂).inv.hom.baseChange k w) := by
    rintro d₁ _ _ _ _ rfl
    rfl
  exact cast _ _ _ _ _ hd

end DrawnRecord

namespace Theory

variable {k : Type} [CommRing k] [Module.Flat ℤ k] {A : Theory.{0} k 2}

omit [Module.Flat ℤ k] in
/-- An equation between the images in the sum over the degrees is one between the classes. -/
private theorem eq_smul_of_eq_smul {V : ℤ × ℤ → Type} [∀ q, AddCommGroup (V q)]
    [∀ q, Module k (V q)] {W : ℤ → Type} [∀ h, AddCommGroup (W h)] [∀ h, Module k (W h)]
    {P : ∀ q : ℤ × ℤ, Submodule k (W q.1)} (e : ∀ q, V q ≃ₗ[k] P q) {q q' : ℤ × ℤ} (hq : q' = q)
    (z : k) (y : V q) (y' : V q')
    (hy : DirectSum.lof k ℤ W q'.1 (e q' y').val = z • DirectSum.lof k ℤ W q.1 (e q y).val) :
    DirectSum.of V q' y' = z • DirectSum.of V q y := by
  subst hq
  rw [← map_smul] at hy
  obtain rfl : y' = z • y :=
    (e _).injective (Subtype.ext (by simpa using DirectSum.of_injective _ hy))
  exact map_smul (DirectSum.lof k _ V _) z y

/-- **Reversed components.**  The homology of the vertical mirror of a drawn link and that of the
link with the components `a` reversed are isomorphic with the bidegree moved by `(-d, d)`, and
shells of cobordisms with the same points commute with the isomorphisms up to one sign. -/
theorem IsKhRTwo.exists_flipEquivs (hA : A.IsKhRTwo) (so : StateOrders) :
    ∃ θ : ∀ (X : DrawnRecord) (a : Fin X.frame.n → Bool) (K K' : SphereLink),
        IsVerticalMirror K X.link → IsVerticalMirror K' (X.flipRecord a).link → ∀ p,
          A.space K p ≃ₗ[k] A.space K' (flipDegree (X.flipShift a) p),
      ∀ (X Y : DrawnRecord) (a : Fin X.frame.n → Bool) (b : Fin Y.frame.n → Bool)
        (K M K' M' : SphereLink) (hK : IsVerticalMirror K X.link) (hM : IsVerticalMirror M Y.link)
        (hK' : IsVerticalMirror K' (X.flipRecord a).link)
        (hM' : IsVerticalMirror M' (Y.flipRecord b).link)
        (S : Knot.LinkCobordism X.link Y.link)
        (S' : Knot.LinkCobordism (X.flipRecord a).link (Y.flipRecord b).link)
        (E : Diagram (fun _ : Unit => K) M) (E' : Diagram (fun _ : Unit => K') M'),
        S'.carrier = S.carrier → E.IsShellOf S → E'.IsShellOf S' →
          X.flipShift a = Y.flipShift b ∧ ∃ s : k, (s = 1 ∨ s = -1) ∧ ∀ p (x : A.space K p),
            DirectSum.of (fun q => A.space M' q)
                (E'.surface.degree 2 fun _ : Unit => flipDegree (X.flipShift a) p)
                (A.evaluate E' (fun _ => flipDegree (X.flipShift a) p)
                  fun _ => θ X a K K' hK hK' p x) =
              s • DirectSum.of (fun q => A.space M' q)
                (flipDegree (Y.flipShift b) (E.surface.degree 2 fun _ : Unit => p))
                (θ Y b M M' hM hM' _ (A.evaluate E (fun _ => p) fun _ => x)) := by
  obtain ⟨e, he⟩ := hA.shellLaw so
  let θ : ∀ (X : DrawnRecord) (a : Fin X.frame.n → Bool) (K K' : SphereLink),
      IsVerticalMirror K X.link → IsVerticalMirror K' (X.flipRecord a).link → ∀ p,
        A.space K p ≃ₗ[k] A.space K' (flipDegree (X.flipShift a) p) := fun X a K K' hK hK' p =>
    (e X.diagram X.frame X.shows' K hK p).trans
      ((X.flipPart a so k p).trans
        (e _ (X.flipRecord a).frame (X.flipRecord a).shows' K' hK' _).symm)
  have hθ : ∀ (X : DrawnRecord) (a : Fin X.frame.n → Bool) (K K' : SphereLink)
      (hK : IsVerticalMirror K X.link) (hK' : IsVerticalMirror K' (X.flipRecord a).link) p
      (x : A.space K p),
      (e _ (X.flipRecord a).frame (X.flipRecord a).shows' K' hK' _ (θ X a K K' hK hK' p x)).val =
        X.flipEquiv a so k p.1 (e X.diagram X.frame X.shows' K hK p x).val :=
    fun X a K K' hK hK' p x => (congrArg Subtype.val
      ((e _ (X.flipRecord a).frame (X.flipRecord a).shows' K' hK' _).apply_symm_apply _)).trans
      (X.coe_flipPart a so k p _)
  refine ⟨θ, fun X Y a b K M K' M' hK hM hK' hM' S S' E E' hcar hE hE' => ?_⟩
  obtain ⟨m, J, hm, hJ⟩ := DrawnRecord.exists_movie S
  obtain ⟨m', J', hm', hJ'⟩ := DrawnRecord.exists_movie (X := X.flipRecord a)
    (Y := Y.flipRecord b) S'
  obtain ⟨hd, c, hc₁, hc⟩ :=
    DrawnRecord.exists_sign_flipSum_movies (so := so) (k := k) S S' hcar hm hm'
  refine ⟨hd, ?_⟩
  obtain ⟨s, hs, hsE⟩ := he _ _ _ _ X.shows' Y.shows' K M hK hM S S m J E hJ hm (.refl _) hE
  obtain ⟨s', hs', hsE'⟩ := he _ _ _ _ (X.flipRecord a).shows' (Y.flipRecord b).shows' K' M' hK'
    hM' S' S' m' J' E' hJ' hm' (.refl _) hE'
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> simp
  refine ⟨s' * c * s, ?_, fun p x => ?_⟩
  · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
      rcases hc₁ with e' | e' <;> simp [e']
  have hdeg : (E'.surface.degree 2 fun _ : Unit => flipDegree (X.flipShift a) p) =
      flipDegree (Y.flipShift b) (E.surface.degree 2 fun _ : Unit => p) := by
    have hsurf : E'.surface.carrier = E.surface.carrier := by
      rw [hE'.2, hE.2]
      unfold Knot.LinkCobordism.surface
      rw [hcar]
    have hχ : AlgebraicTopology.eulerCharacteristic E'.surface.carrier =
        AlgebraicTopology.eulerCharacteristic E.surface.carrier :=
      congrArg (fun u : Set (EuclideanSpace ℝ (Fin 4)) =>
        AlgebraicTopology.eulerCharacteristic u) hsurf
    simp only [Surface.degree, Fintype.sum_unique, flipDegree, hd, hχ]
    abel
  refine eq_smul_of_eq_smul (W := fun h => k ⊗[ℤ] khTotal so (Y.flipRecord b).diagram h)
    (P := fun q => (khRTwoPart so (Y.flipRecord b).diagram q).baseChange k)
    (fun q => e _ (Y.flipRecord b).frame (Y.flipRecord b).shows' M' hM' q) hdeg _ _ _ ?_
  rw [hsE' _ (θ X a K K' hK hK' p x), hθ, hθ]
  have h2 := congrArg (Y.flipSum b so k) (hsE p x)
  rw [map_smul, DrawnRecord.flipSum, DirectSum.toModule_lof, ← DrawnRecord.flipSum] at h2
  refine Eq.trans ?_ (congrArg (fun v => (s' * c * s) • v) h2).symm
  rw [smul_smul, mul_assoc _ s s, hss, mul_one, mul_smul]
  exact congrArg (fun v => s' • v) (hc p.1 _)

end Theory

end Lasagna

end
