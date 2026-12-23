import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.DetCohomology.TwoTerm
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The determinant of cohomology of a family of sheaves on a curve

For a curve `X` over a field `k`, a `k`-scheme `S` and a vector bundle `E` on `X × S`, the
complex `Rp_*E` on `S`, `p` the projection, is perfect with amplitude in `[0, 1]`: over an affine
open `V` of `S` it is computed by the Čech complex of the cover of `p⁻¹ V` by the affine opens
`U × V`, `U` running over all affine opens of `X`, cut off after degree one. A trivialisation of
the determinant line over `V` is given by a resolution of this complex by finite free modules in
degrees `0` and `1`. The line `D(E)` consists of the families of functions indexed by resolutions
that transform by the determinants of the maps between resolutions.

## Main definitions

* `AlgebraicGeometry.detCohomology f S E`: the `O_S`-module `D(E)`.
* `AlgebraicGeometry.detCohomologyMap`: its functoriality in isomorphisms of `E`.
* `AlgebraicGeometry.IsDetBaseChange`: the characterisation of its base change maps.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Matrix

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

namespace DetCohomology

variable (f : X ⟶ Spec (.of k)) (S : Over (Spec (.of k)))

/-- The product `X × S` over `k`. -/
abbrev Total : Scheme.{u} := pullback f S.hom

/-- The open `U × V` of `X × S`. -/
def box (U : X.Opens) (V : S.left.Opens) : (Total f S).Opens :=
  pullback.fst f S.hom ⁻¹ᵁ U ⊓ pullback.snd f S.hom ⁻¹ᵁ V

variable {f S}

theorem box_le_preimage (U : X.Opens) (V : S.left.Opens) :
    box f S U V ≤ pullback.snd f S.hom ⁻¹ᵁ V :=
  fun _ h => h.2

theorem box_mono {U U' : X.Opens} {V V' : S.left.Opens} (hU : U' ≤ U) (hV : V' ≤ V) :
    box f S U' V' ≤ box f S U V :=
  fun _ h => ⟨hU h.1, hV h.2⟩

/-- Restriction of a function on `S` to a smaller open. -/
abbrev resFun {W V : S.left.Opens} (h : W ≤ V) : Γ(S.left, V) →+* Γ(S.left, W) :=
  (S.left.presheaf.map (homOfLE h).op).hom

variable {E E' : (Total f S).Modules}

/-- Restriction of sections of a module on `X × S` to a smaller open. -/
abbrev resSec {Y : Scheme.{u}} (M : Y.Modules) {A B : Y.Opens} (h : B ≤ A) :
    Γ(M, A) →+ Γ(M, B) :=
  (M.presheaf.map (homOfLE h).op).hom

theorem resSec_resSec {Y : Scheme.{u}} (M : Y.Modules) {A B C : Y.Opens} (h : B ≤ A) (h' : C ≤ B)
    (x : Γ(M, A)) : resSec M h' (resSec M h x) = resSec M (h'.trans h) x := by
  rw [resSec, resSec, resSec, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- The action of a function on an open `V` of `S` on sections over `U × V`. -/
def act {U : X.Opens} {V : S.left.Opens} (r : Γ(S.left, V)) (m : Γ(E, box f S U V)) :
    Γ(E, box f S U V) :=
  (pullback.snd f S.hom).appLE V (box f S U V) (box_le_preimage U V) r • m

/-- Čech cochains of degree `0` over `V`: a section on `U × V` for each affine open `U` of `X`. -/
abbrev Cochain₀ (E : (Total f S).Modules) (V : S.left.Opens) : Type u :=
  ∀ U : X.affineOpens, Γ(E, box f S U V)

/-- Čech cochains of degree `1` over `V`: a section on `(U ∩ U') × V` for each pair of affine
opens of `X`. -/
abbrev Cochain₁ (E : (Total f S).Modules) (V : S.left.Opens) : Type u :=
  ∀ U U' : X.affineOpens, Γ(E, box f S (U.1 ⊓ U'.1) V)

variable {V W : S.left.Opens}

/-- The Čech differential. -/
def differential (c : Cochain₀ E V) : Cochain₁ E V := fun U U' =>
  resSec E (box_mono inf_le_right le_rfl) (c U') - resSec E (box_mono inf_le_left le_rfl) (c U)

/-- The cocycle condition in degree `1`. -/
def IsCocycle (s : Cochain₁ E V) : Prop :=
  ∀ U U' U'' : X.affineOpens,
    resSec E (box_mono (U' := U.1 ⊓ U'.1 ⊓ U''.1) (le_inf (inf_le_left.trans inf_le_left)
        inf_le_right) le_rfl) (s U U'') =
      resSec E (box_mono inf_le_left le_rfl) (s U U') +
        resSec E (box_mono (le_inf (inf_le_left.trans inf_le_right) inf_le_right) le_rfl) (s U' U'')

/-- The linear combination of degree `0` cochains with coefficients functions on `V`. -/
def combination₀ {n : ℕ} (e : Fin n → Cochain₀ E V) (x : Fin n → Γ(S.left, V)) :
    Cochain₀ E V :=
  fun U => ∑ i, act (x i) (e i U)

/-- The linear combination of degree `1` cochains with coefficients functions on `V`. -/
def combination₁ {n : ℕ} (e : Fin n → Cochain₁ E V) (x : Fin n → Γ(S.left, V)) :
    Cochain₁ E V :=
  fun U U' => ∑ i, act (x i) (e i U U')

/-- Restriction of degree `0` cochains to a smaller open of `S`. -/
def restrict₀ (h : W ≤ V) (c : Cochain₀ E V) : Cochain₀ E W :=
  fun U => resSec E (box_mono le_rfl h) (c U)

/-- Restriction of degree `1` cochains to a smaller open of `S`. -/
def restrict₁ (h : W ≤ V) (c : Cochain₁ E V) : Cochain₁ E W :=
  fun U U' => resSec E (box_mono le_rfl h) (c U U')

/-- A complex of finite free modules in degrees `0` and `1` over `V`, given by the matrix of its
differential, with a cochain for each basis vector. -/
@[ext]
structure Frame (E : (Total f S).Modules) (V : S.left.Opens) where
  /-- The rank in degree `0`. -/
  rank₀ : ℕ
  /-- The rank in degree `1`. -/
  rank₁ : ℕ
  /-- The matrix of the differential. -/
  d : Matrix (Fin rank₁) (Fin rank₀) Γ(S.left, V)
  /-- The cochains of the basis vectors in degree `0`. -/
  gen₀ : Fin rank₀ → Cochain₀ E V
  /-- The cochains of the basis vectors in degree `1`. -/
  gen₁ : Fin rank₁ → Cochain₁ E V

/-- The restriction of a frame to a smaller open. -/
def Frame.restrict (a : Frame E V) (h : W ≤ V) : Frame E W :=
  ⟨a.rank₀, a.rank₁, a.d.map (resFun h), fun i => restrict₀ h (a.gen₀ i),
    fun i => restrict₁ h (a.gen₁ i)⟩

theorem Frame.restrict_restrict {W' : S.left.Opens} (a : Frame E V) (h : W ≤ V) (h' : W' ≤ W) :
    (a.restrict h).restrict h' = a.restrict (h'.trans h) := by
  simp only [Frame.restrict, Matrix.map_map, Frame.mk.injEq, heq_eq_eq, true_and]
  refine ⟨?_, funext fun i => funext fun U => resSec_resSec E _ _ _,
    funext fun i => funext fun U => funext fun U' => resSec_resSec E _ _ _⟩
  ext i j
  simp only [Matrix.map_apply, Function.comp_apply, resFun]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- A frame maps to the truncated Čech complex and is bijective on cohomology in degrees `0`
and `1`. -/
structure Frame.IsQuasiIso (a : Frame E V) : Prop where
  cocycle : ∀ j, IsCocycle (a.gen₁ j)
  comm : ∀ i, differential (a.gen₀ i) = combination₁ a.gen₁ fun j => a.d j i
  injective₀ : ∀ x, a.d *ᵥ x = 0 → combination₀ a.gen₀ x = 0 → x = 0
  surjective₀ : ∀ c, differential c = 0 → ∃ x, a.d *ᵥ x = 0 ∧ combination₀ a.gen₀ x = c
  injective₁ : ∀ y c, combination₁ a.gen₁ y = differential c → ∃ x, a.d *ᵥ x = y
  surjective₁ : ∀ s, IsCocycle s → ∃ y c, s = combination₁ a.gen₁ y + differential c

/-- A free resolution in degrees `0` and `1` of `Rp_*E` over an affine open `V`: a frame that is
a quasi-isomorphism to the truncated Čech complex over each affine open contained in `V`. -/
@[ext]
structure Resolution (E : (Total f S).Modules) (V : S.left.affineOpens) extends Frame E V.1 where
  isQuasiIso : ∀ (W : S.left.affineOpens) (h : W.1 ≤ V.1), (toFrame.restrict h).IsQuasiIso

/-- The restriction of a resolution to a smaller affine open. -/
def Resolution.restrict {V W : S.left.affineOpens} (a : Resolution E V) (h : W.1 ≤ V.1) :
    Resolution E W where
  toFrame := a.toFrame.restrict h
  isQuasiIso W' h' := by
    rw [Frame.restrict_restrict]
    exact a.isQuasiIso W' _

theorem Resolution.restrict_restrict {V W W' : S.left.affineOpens} (a : Resolution E V)
    (h : W.1 ≤ V.1) (h' : W'.1 ≤ W.1) :
    (a.restrict h).restrict h' = a.restrict (h'.trans h) := by
  have := a.toFrame.restrict_restrict h h'
  cases a
  simp only [Resolution.restrict, Resolution.mk.injEq]
  exact this

/-- `(f₀, f₁)` is a map from the frame `a` to the frame `b` compatible with the maps to the Čech
complex up to the homotopy `t`. -/
structure IsLift (a b : Frame E V) (f₀ : Matrix (Fin b.rank₀) (Fin a.rank₀) Γ(S.left, V))
    (f₁ : Matrix (Fin b.rank₁) (Fin a.rank₁) Γ(S.left, V))
    (t : Fin a.rank₁ → Cochain₀ E V) : Prop where
  comm : b.d * f₀ = f₁ * a.d
  deg₀ : ∀ i, combination₀ b.gen₀ (fun j => f₀ j i) =
    a.gen₀ i + combination₀ t fun j => a.d j i
  deg₁ : ∀ i, combination₁ b.gen₁ (fun j => f₁ j i) = a.gen₁ i + differential (t i)

/-- `δ` is the determinant of some map from the frame `a` to the frame `b` over the Čech
complex. -/
def IsTransition (a b : Frame E V) (δ : Γ(S.left, V)) : Prop :=
  ∃ f₀ f₁ t, IsLift a b f₀ f₁ t ∧ IsTwoTermDet a.d b.d f₀ f₁ δ

theorem resSec_act {U : X.Opens} (h : W ≤ V) (r : Γ(S.left, V)) (m : Γ(E, box f S U V)) :
    resSec E (box_mono le_rfl h) (act r m) = act (resFun h r) (resSec E (box_mono le_rfl h) m) := by
  refine (E.map_smul (homOfLE (box_mono le_rfl h)) _ _).trans ?_
  refine congrArg (· • _) (ConcreteCategory.congr_hom
    ((Scheme.Hom.appLE_map (pullback.snd f S.hom) (box_le_preimage U V)
      (homOfLE (box_mono le_rfl h)).op).trans
      (Scheme.Hom.map_appLE (pullback.snd f S.hom) (box_le_preimage U W) (homOfLE h).op).symm) r)

/-- The determinant of a map of frames restricts to the determinant of its restriction. -/
theorem IsTransition.restrict {a b : Frame E V} {δ : Γ(S.left, V)} (hd : IsTransition a b δ)
    (h : W ≤ V) : IsTransition (a.restrict h) (b.restrict h) (resFun h δ) := by
  obtain ⟨f₀, f₁, t, ⟨hc, h₀, h₁⟩, -, e, u, v, huv, hδ, hdet⟩ := hd
  refine ⟨f₀.map (resFun h), f₁.map (resFun h), fun i => restrict₀ h (t i), ⟨?_, ?_, ?_⟩,
    Matrix.map_mul.symm.trans ((congrArg (·.map (resFun h)) hc).trans Matrix.map_mul),
    e, u.map (resFun h), v.map (resFun h), ?_, hδ.map _, ?_⟩
  · exact Matrix.map_mul.symm.trans ((congrArg (·.map (resFun h)) hc).trans Matrix.map_mul)
  · intro i
    funext U
    have := congrArg (resSec E (box_mono le_rfl h)) (congrFun (h₀ i) U)
    simp only [combination₀, Pi.add_apply, map_add, map_sum, resSec_act h] at this
    exact this
  · intro i
    funext U U'
    have := congrArg (resSec E (box_mono le_rfl h)) (congrFun (congrFun (h₁ i) U) U')
    simp only [combination₁, differential, Pi.add_apply, map_add, map_sub, map_sum, resSec_act h,
      resSec_resSec] at this
    refine this.trans ?_
    simp only [restrict₁, restrict₀, differential, Frame.restrict, Pi.add_apply, resSec_resSec]
  · have := congrArg (·.map (resFun h)) huv
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul] at this
    exact this.trans (Matrix.map_one _ (map_zero _) (map_one _))
  · rw [hdet, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
    congr 2
    simp only [coneBlock, RingHom.mapMatrix_apply, Frame.restrict, ← fromBlocks_map,
      Matrix.submatrix_map]
    rfl

variable (E)

/-- Families of functions indexed by the resolutions over the affine opens inside `U`. -/
abbrev Family (U : S.left.Opens) : Type u :=
  ∀ V : {V : S.left.affineOpens // V.1 ≤ U}, Resolution E V.1 → Γ(S.left, V.1.1)

/-- The condition on a family to be a section of the determinant line: it is compatible with
restriction, and is multiplied by `δ` along a map of resolutions of determinant `δ`. -/
def IsSection {U : S.left.Opens} (ω : Family E U) : Prop :=
  (∀ (V W : S.left.affineOpens) (hV : V.1 ≤ U) (h : W.1 ≤ V.1) (a : Resolution E V),
      resFun h (ω ⟨V, hV⟩ a) = ω ⟨W, h.trans hV⟩ (a.restrict h)) ∧
    ∀ (V : S.left.affineOpens) (hV : V.1 ≤ U) (a b : Resolution E V) (δ : Γ(S.left, V.1)),
      IsTransition a.toFrame b.toFrame δ → ω ⟨V, hV⟩ b = δ * ω ⟨V, hV⟩ a

/-- The sections of the determinant line over `U`. -/
def sections (U : S.left.Opens) : AddSubgroup (Family E U) where
  carrier := {ω | IsSection E ω}
  add_mem' {ω η} hω hη := ⟨fun V W hV h a => by simp [hω.1 V W hV h a, hη.1 V W hV h a],
    fun V hV a b δ hd => by simp [hω.2 V hV a b δ hd, hη.2 V hV a b δ hd, mul_add]⟩
  zero_mem' := ⟨fun V W hV h a => by simp, fun V hV a b δ hd => by simp⟩
  neg_mem' {ω} hω := ⟨fun V W hV h a => by simp [hω.1 V W hV h a],
    fun V hV a b δ hd => by simp [hω.2 V hV a b δ hd]⟩

variable {E}

/-- A function on `U` times a section. -/
instance sectionsSMul (U : S.left.Opens) : SMul Γ(S.left, U) (sections E U) where
  smul r ω := ⟨fun V a => resFun V.2 r * ω.1 V a, fun V W hV h a => by
      rw [map_mul, ω.2.1 V W hV h a]
      congr 1
      rw [resFun, resFun, resFun, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl,
    fun V hV a b δ hd => by
      simp only [ω.2.2 V hV a b δ hd]
      rw [mul_left_comm]⟩

theorem smul_apply {U : S.left.Opens} (r : Γ(S.left, U)) (ω : sections E U)
    (V : {V : S.left.affineOpens // V.1 ≤ U}) (a : Resolution E V.1) :
    (r • ω).1 V a = resFun V.2 r * ω.1 V a :=
  rfl

instance sectionsModule (U : S.left.Opens) : Module Γ(S.left, U) (sections E U) where
  one_smul ω := Subtype.ext <| funext₂ fun V a => by simp [smul_apply]
  mul_smul r s ω := Subtype.ext <| funext₂ fun V a => by simp [smul_apply, mul_assoc]
  smul_zero r := Subtype.ext <| funext₂ fun V a => by simp [smul_apply]
  smul_add r ω η := Subtype.ext <| funext₂ fun V a => by simp [smul_apply, mul_add]
  add_smul r s ω := Subtype.ext <| funext₂ fun V a => by simp [smul_apply, add_mul]
  zero_smul ω := Subtype.ext <| funext₂ fun V a => by simp [smul_apply]

/-- Restriction of sections of the determinant line to a smaller open. -/
def restrictSections {U U' : S.left.Opens} (h : U' ≤ U) : sections E U →+ sections E U' where
  toFun ω := ⟨fun V => ω.1 ⟨V.1, V.2.trans h⟩,
    fun V W hV hW a => ω.2.1 V W (hV.trans h) hW a, fun V hV => ω.2.2 V (hV.trans h)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable (E)

/-- The presheaf of sections of the determinant line. -/
def presheafAb : TopCat.Presheaf Ab.{u} S.left where
  obj U := AddCommGrpCat.of (sections E U.unop)
  map i := AddCommGrpCat.ofHom (restrictSections i.unop.le)

/-- The sections of the determinant line form a presheaf of `O_S`-modules. -/
def presheafOfModules : S.left.PresheafOfModules :=
  letI (U : (Opens S.left)ᵒᵖ) : Module (S.left.ringCatSheaf.obj.obj U)
      ((presheafAb E).obj U) :=
    inferInstanceAs (Module Γ(S.left, U.unop) (sections E U.unop))
  _root_.PresheafOfModules.ofPresheaf (R := S.left.ringCatSheaf.obj) (presheafAb E)
    fun U U' i r ω => Subtype.ext <| funext₂ fun V a => by
      change resFun (V.2.trans i.unop.le) r * ω.1 ⟨V.1, _⟩ a =
        resFun V.2 (S.left.presheaf.map i r) * ω.1 ⟨V.1, _⟩ a
      congr 1
      exact ConcreteCategory.congr_hom
        (S.left.presheaf.map_comp i (homOfLE V.2).op) r

/-- The determinant line is a sheaf: sections over the members of a cover glue, as a resolution
restricts to each affine open contained in a member. -/
theorem isSheaf_presheafAb : TopCat.Presheaf.IsSheaf (presheafAb E) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U s hs
  let O : TopCat.Sheaf CommRingCat.{u} S.left := ⟨S.left.presheaf, S.left.IsSheaf⟩
  -- compatibility of the given sections on affine opens lying in two members of the cover
  have hs' : ∀ i j (W : S.left.affineOpens) (hi : W.1 ≤ U i) (hj : W.1 ≤ U j)
      (a : Resolution E W), (s i).1 ⟨W, hi⟩ a = (s j).1 ⟨W, hj⟩ a := fun i j W hi hj a =>
    congrFun (congrFun (congrArg Subtype.val (hs i j)) ⟨W, le_inf hi hj⟩) a
  -- the affine opens inside `V` and inside some member of the cover
  let Idx (V : S.left.Opens) := {p : ι × S.left.affineOpens // p.2.1 ≤ V ∧ p.2.1 ≤ U p.1}
  have cover : ∀ V : S.left.Opens, V ≤ iSup U → V ≤ ⨆ p : Idx V, p.1.2.1 := by
    intro V hV x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hV hx)
    obtain ⟨W, hW, hxW, hWV⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
      (show x ∈ V ⊓ U i from ⟨hx, hi⟩)
    exact Opens.mem_iSup.2 ⟨⟨⟨i, ⟨W, hW⟩⟩, hWV.trans inf_le_left, hWV.trans inf_le_right⟩, hxW⟩
  -- equality of functions may be tested on those opens
  have local_eq : ∀ (V : S.left.Opens), V ≤ iSup U → ∀ x y : Γ(S.left, V),
      (∀ p : Idx V, resFun p.2.1 x = resFun p.2.1 y) → x = y := fun V hV x y h =>
    O.eq_of_locally_eq' (fun p : Idx V => p.1.2.1) V (fun p => homOfLE p.2.1) (cover V hV) x y h
  have glue : ∀ (V : {V : S.left.affineOpens // V.1 ≤ iSup U}) (a : Resolution E V.1),
      ∃ g : Γ(S.left, V.1.1), ∀ p : Idx V.1.1,
        resFun p.2.1 g = (s p.1.1).1 ⟨p.1.2, p.2.2⟩ (a.restrict p.2.1) := by
    intro V a
    obtain ⟨g, hg, -⟩ := O.existsUnique_gluing' (fun p : Idx V.1.1 => p.1.2.1) V.1.1
      (fun p => homOfLE p.2.1) (cover _ V.2)
      (fun p => (s p.1.1).1 ⟨p.1.2, p.2.2⟩ (a.restrict p.2.1)) (by
        intro p q
        refine O.eq_of_locally_eq'
          (fun W : {W : S.left.affineOpens // W.1 ≤ p.1.2.1 ⊓ q.1.2.1} => W.1.1) _
          (fun W => homOfLE W.2) (fun x hx => ?_) _ _ fun W => ?_
        · obtain ⟨W, hW, hxW, hW'⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens hx
          exact Opens.mem_iSup.2 ⟨⟨⟨W, hW⟩, hW'⟩, hxW⟩
        · have hp : W.1.1 ≤ p.1.2.1 := W.2.trans inf_le_left
          have hq : W.1.1 ≤ q.1.2.1 := W.2.trans inf_le_right
          have ep := (s p.1.1).2.1 p.1.2 W.1 p.2.2 hp (a.restrict p.2.1)
          have eq' := (s q.1.1).2.1 q.1.2 W.1 q.2.2 hq (a.restrict q.2.1)
          rw [Resolution.restrict_restrict] at ep eq'
          rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
            ← Functor.map_comp]
          exact ep.trans
            ((hs' p.1.1 q.1.1 W.1 (hp.trans p.2.2) (hq.trans q.2.2) _).trans eq'.symm))
    exact ⟨g, hg⟩
  choose g hg using glue
  refine ⟨⟨g, fun V W hV h a => ?_, fun V hV a b δ hd => ?_⟩, fun i => ?_, fun t ht => ?_⟩
  · refine local_eq W.1 (h.trans hV) _ _ fun p => ?_
    rw [hg ⟨W, h.trans hV⟩ (a.restrict h) p, Resolution.restrict_restrict]
    refine Eq.trans ?_ (hg ⟨V, hV⟩ a ⟨p.1, p.2.1.trans h, p.2.2⟩)
    exact (ConcreteCategory.congr_hom
      (S.left.presheaf.map_comp (homOfLE h).op (homOfLE p.2.1).op) _).symm
  · refine local_eq V.1 hV _ _ fun p => ?_
    rw [map_mul, hg ⟨V, hV⟩ b p, hg ⟨V, hV⟩ a p]
    exact (s p.1.1).2.2 p.1.2 p.2.2 _ _ _ (hd.restrict p.2.1)
  · refine Subtype.ext (funext₂ fun V a => ?_)
    show g ⟨V.1, V.2.trans (le_iSup U i)⟩ a = (s i).1 V a
    refine local_eq V.1.1 (V.2.trans (le_iSup U i)) _ _ fun p => ?_
    rw [hg ⟨V.1, _⟩ a p, (s i).2.1 V.1 p.1.2 V.2 p.2.1 a]
    exact hs' _ _ _ _ _ _
  · refine Subtype.ext (funext₂ fun V a => ?_)
    refine local_eq V.1.1 V.2 _ _ fun p => ?_
    rw [t.2.1 V.1 p.1.2 V.2 p.2.1 a, hg V a p, ← ht p.1.1]
    rfl

variable {E}

/-- The image of sections under a map of modules, on cochains of degree `0`. -/
def mapCochain₀ (φ : E ⟶ E') (c : Cochain₀ E V) : Cochain₀ E' V :=
  fun U => φ.app (box f S U V) (c U)

/-- The image of sections under a map of modules, on cochains of degree `1`. -/
def mapCochain₁ (φ : E ⟶ E') (c : Cochain₁ E V) : Cochain₁ E' V :=
  fun U U' => φ.app (box f S (U.1 ⊓ U'.1) V) (c U U')

theorem app_resSec {Y : Scheme.{u}} {M N : Y.Modules} (φ : M ⟶ N) {A B : Y.Opens} (h : B ≤ A)
    (x : Γ(M, A)) : φ.app B (resSec M h x) = resSec N h (φ.app A x) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) x

theorem app_act {U : X.Opens} (φ : E ⟶ E') (r : Γ(S.left, V)) (m : Γ(E, box f S U V)) :
    φ.app (box f S U V) (act r m) = act r (φ.app (box f S U V) m) :=
  φ.app_smul _ _

theorem mapCochain₁_differential (φ : E ⟶ E') (c : Cochain₀ E V) :
    mapCochain₁ φ (differential c) = differential (mapCochain₀ φ c) := by
  funext U U'
  simp only [mapCochain₁, mapCochain₀, differential, map_sub, app_resSec]

theorem mapCochain₀_combination₀ (φ : E ⟶ E') {n : ℕ} (e : Fin n → Cochain₀ E V)
    (x : Fin n → Γ(S.left, V)) :
    mapCochain₀ φ (combination₀ e x) = combination₀ (fun i => mapCochain₀ φ (e i)) x := by
  funext U
  simp only [mapCochain₀, combination₀, map_sum, app_act]

theorem mapCochain₁_combination₁ (φ : E ⟶ E') {n : ℕ} (e : Fin n → Cochain₁ E V)
    (x : Fin n → Γ(S.left, V)) :
    mapCochain₁ φ (combination₁ e x) = combination₁ (fun i => mapCochain₁ φ (e i)) x := by
  funext U U'
  simp only [mapCochain₁, combination₁, map_sum, app_act]

theorem IsCocycle.map {s : Cochain₁ E V} (hs : IsCocycle s) (φ : E ⟶ E') :
    IsCocycle (mapCochain₁ φ s) := fun U U' U'' => by
  simp only [mapCochain₁, ← app_resSec, ← map_add]
  rw [hs U U' U'']

/-- The image of a frame under a map of modules. -/
def Frame.map (φ : E ⟶ E') (a : Frame E V) : Frame E' V :=
  ⟨a.rank₀, a.rank₁, a.d, fun i => mapCochain₀ φ (a.gen₀ i), fun i => mapCochain₁ φ (a.gen₁ i)⟩

theorem Frame.map_restrict (φ : E ⟶ E') (a : Frame E V) (h : W ≤ V) :
    (a.map φ).restrict h = (a.restrict h).map φ := by
  simp only [Frame.map, Frame.restrict]
  congr 1 <;> funext i U
  · exact (app_resSec φ _ _).symm
  · exact funext fun U' => (app_resSec φ _ _).symm

theorem mapCochain₀_hom_inv (e : E ≅ E') (c : Cochain₀ E' V) :
    mapCochain₀ e.hom (mapCochain₀ e.inv c) = c :=
  funext fun U => ConcreteCategory.congr_hom
    (congrArg (fun φ : E' ⟶ E' => φ.app (box f S U V)) e.inv_hom_id) (c U)

theorem mapCochain₁_hom_inv (e : E ≅ E') (c : Cochain₁ E' V) :
    mapCochain₁ e.hom (mapCochain₁ e.inv c) = c :=
  funext fun U => funext fun U' => ConcreteCategory.congr_hom
    (congrArg (fun φ : E' ⟶ E' => φ.app (box f S (U.1 ⊓ U'.1) V)) e.inv_hom_id) (c U U')

/-- An isomorphism of modules maps quasi-isomorphisms to quasi-isomorphisms. -/
theorem Frame.IsQuasiIso.map {a : Frame E V} (ha : a.IsQuasiIso) (e : E ≅ E') :
    (a.map e.hom).IsQuasiIso where
  cocycle j := (ha.cocycle j).map e.hom
  comm i := by
    exact (mapCochain₁_differential e.hom (a.gen₀ i)).symm.trans
      ((congrArg (mapCochain₁ e.hom) (ha.comm i)).trans (mapCochain₁_combination₁ e.hom _ _))
  injective₀ x hx h := ha.injective₀ x hx <| by
    have := congrArg (mapCochain₀ e.inv) ((mapCochain₀_combination₀ e.hom a.gen₀ x).trans h)
    refine ((mapCochain₀_hom_inv e.symm _).symm.trans this).trans ?_
    funext U
    simp [mapCochain₀]
  surjective₀ c hc := by
    obtain ⟨x, hx, hxc⟩ := ha.surjective₀ (mapCochain₀ e.inv c) (by
      rw [← mapCochain₁_differential, hc]
      funext U U'
      simp [mapCochain₁])
    exact ⟨x, hx, ((mapCochain₀_combination₀ e.hom a.gen₀ x).symm.trans
      (congrArg (mapCochain₀ e.hom) hxc)).trans (mapCochain₀_hom_inv e c)⟩
  injective₁ y c h := ha.injective₁ y (mapCochain₀ e.inv c) <| by
    rw [← mapCochain₁_differential, ← h]
    exact ((congrArg (mapCochain₁ e.inv) (mapCochain₁_combination₁ e.hom a.gen₁ y).symm).trans
      (mapCochain₁_hom_inv e.symm _)).symm
  surjective₁ s hs := by
    obtain ⟨y, c, hy⟩ := ha.surjective₁ _ (hs.map e.inv)
    refine ⟨y, mapCochain₀ e.hom c, ?_⟩
    refine ((mapCochain₁_hom_inv e s).symm.trans (congrArg (mapCochain₁ e.hom) hy)).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·) (mapCochain₁_combination₁ e.hom a.gen₁ y)
      (mapCochain₁_differential e.hom c))
    funext U U'
    simp [mapCochain₁]

/-- The image of a resolution under an isomorphism of modules. -/
def Resolution.map (e : E ≅ E') {V : S.left.affineOpens} (a : Resolution E V) : Resolution E' V where
  toFrame := a.toFrame.map e.hom
  isQuasiIso W h := by
    rw [Frame.map_restrict]
    exact (a.isQuasiIso W h).map e

theorem Resolution.map_restrict (e : E ≅ E') {V W : S.left.affineOpens} (a : Resolution E V)
    (h : W.1 ≤ V.1) : (a.map e).restrict h = (a.restrict h).map e := by
  simp only [Resolution.map, Resolution.restrict, Frame.map_restrict]

theorem IsTransition.map {a b : Frame E V} {δ : Γ(S.left, V)} (hd : IsTransition a b δ)
    (φ : E ⟶ E') : IsTransition (a.map φ) (b.map φ) δ := by
  obtain ⟨f₀, f₁, t, ⟨hc, h₀, h₁⟩, hdet⟩ := hd
  refine ⟨f₀, f₁, fun i => mapCochain₀ φ (t i), ⟨hc, fun i => ?_, fun i => ?_⟩, hdet⟩
  · exact (mapCochain₀_combination₀ φ _ _).symm.trans ((congrArg (mapCochain₀ φ) (h₀ i)).trans
      (funext fun U => by simp [mapCochain₀, Frame.map, combination₀, map_sum, app_act]))
  · exact (mapCochain₁_combination₁ φ _ _).symm.trans ((congrArg (mapCochain₁ φ) (h₁ i)).trans
      (funext fun U => funext fun U' => by
        simp [mapCochain₁, mapCochain₀, Frame.map, differential, app_resSec]))

/-- The action of an isomorphism `e : E ≅ E'` on sections of the determinant lines: the value at
a resolution of `E'` is the value at the corresponding resolution of `E`. -/
def mapSections (e : E ≅ E') (U : S.left.Opens) : sections E U →ₗ[Γ(S.left, U)] sections E' U where
  toFun ω := ⟨fun V a => ω.1 V (a.map e.symm),
    fun V W hV h a => by
      dsimp only
      rw [ω.2.1 V W hV h, Resolution.map_restrict],
    fun V hV a b δ hd => ω.2.2 V hV _ _ δ (hd.map e.inv)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end DetCohomology

open DetCohomology

variable (f : X ⟶ Spec (.of k)) (S : Over (Spec (.of k)))

/-- The determinant of cohomology `D(E)`: the determinant line `det (Rp_*E)` on `S` of a vector
bundle `E` on `X × S`, `p` the projection to `S`, as an `O_S`-module. A section over `U` is a
rule that gives a function on `V` for each affine open `V ⊆ U` and each resolution of `Rp_*E` on
`V` by free modules in degrees `0` and `1` (see `DetCohomology.Resolution`), compatible with
restriction and multiplied by the determinant of a map of resolutions: the coordinate of the
section in the standard generator of `det P⁰ ⊗ (det P¹)⁻¹`.

See more: glc-i-construction-functor p.11
Convention: lines are ungraded; meant for `X` a smooth projective curve and `E` a vector bundle, where resolutions of `Rp_*E` exist locally; written for any `X` over `k` and any module, where nothing is claimed. -/
def detCohomology (E : (Total f S).Modules) : S.left.Modules where
  val := presheafOfModules E
  isSheaf := isSheaf_presheafAb E

variable {f S}

/-- The action of an isomorphism of vector bundles on determinants of cohomology.

See more: glc-i-construction-functor p.11 -/
def detCohomologyMap {E E' : (Total f S).Modules} (e : E ≅ E') :
    detCohomology f S E ⟶ detCohomology f S E' :=
  ⟨{ app := fun U => ModuleCat.ofHom
      (X := (presheafOfModules E).obj U) (Y := (presheafOfModules E').obj U) (mapSections e U.unop)
     naturality := fun _ => rfl }⟩

variable (f) in
/-- The map `X × S' → X × S` of a map of `k`-schemes `φ : S' → S`. -/
abbrev totalMap {S' : Over (Spec (.of k))} (φ : S' ⟶ S) : Total f S' ⟶ Total f S :=
  pullback.lift (pullback.fst f S'.hom) (pullback.snd f S'.hom ≫ φ.left)
    (by rw [Category.assoc, Over.w φ]; exact pullback.condition)

namespace DetCohomology

variable {E : (Total f S).Modules} {S' : Over (Spec (.of k))}

/-- The value of a section of `D(E)` at a resolution. -/
def value {U : S.left.Opens} (ω : Γ(detCohomology f S E, U)) (V : S.left.affineOpens)
    (hV : V.1 ≤ U) (a : Resolution E V) : Γ(S.left, V.1) :=
  (show sections E U from ω).1 ⟨V, hV⟩ a

theorem box_le_preimage_totalMap (φ : S' ⟶ S) (U : X.Opens) {V : S.left.Opens}
    {V' : S'.left.Opens} (h : V' ≤ φ.left ⁻¹ᵁ V) :
    box f S' U V' ≤ totalMap f φ ⁻¹ᵁ box f S U V := by
  intro x hx
  refine ⟨?_, ?_⟩
  · show (totalMap f φ ≫ pullback.fst f S.hom) x ∈ U
    rw [totalMap, pullback.lift_fst]
    exact hx.1
  · show (totalMap f φ ≫ pullback.snd f S.hom) x ∈ V
    rw [totalMap, pullback.lift_snd]
    exact h hx.2

/-- The pullback of a section over `U × V` to `U × V'`. -/
def pullbackSection (φ : S' ⟶ S) {U : X.Opens} {V : S.left.Opens} {V' : S'.left.Opens}
    (h : V' ≤ φ.left ⁻¹ᵁ V) (m : Γ(E, box f S U V)) :
    Γ((Scheme.Modules.pullback (totalMap f φ)).obj E, box f S' U V') :=
  resSec ((Scheme.Modules.pullback (totalMap f φ)).obj E) (box_le_preimage_totalMap φ U h)
    (((Scheme.Modules.pullbackPushforwardAdjunction (totalMap f φ)).unit.app E).app _ m)

/-- The pullback of a frame along a map of bases. -/
def Frame.pullback (φ : S' ⟶ S) {V : S.left.Opens} {V' : S'.left.Opens}
    (h : V' ≤ φ.left ⁻¹ᵁ V) (a : Frame E V) :
    Frame ((Scheme.Modules.pullback (totalMap f φ)).obj E) V' :=
  ⟨a.rank₀, a.rank₁, a.d.map (φ.left.appLE V V' h).hom,
    fun i U => pullbackSection φ h (a.gen₀ i U),
    fun i U U' => pullbackSection φ h (a.gen₁ i U U')⟩

end DetCohomology

/-- `β` is the base change map of determinants of cohomology along `φ : S' → S`: it carries the
standard generator of a resolution of `Rp_*E` on `V`, pulled back to `V'`, to `δ` times that of a
resolution of the pullback of `E` to which it maps by a map of determinant `δ`.

See more: glc-i-construction-functor p.11
Convention: the map is pinned by its values on resolutions; this is meant for vector bundles on a curve, where resolutions exist locally. -/
def IsDetBaseChange {S' : Over (Spec (.of k))} (φ : S' ⟶ S) (E : (Total f S).Modules)
    (β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)) : Prop :=
  ∀ (U : S.left.Opens) (ω : Γ(detCohomology f S E, U)) (V : S.left.affineOpens) (hV : V.1 ≤ U)
    (V' : S'.left.affineOpens) (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) (a : Resolution E V)
    (b : Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) V')
    (δ : Γ(S'.left, V'.1)),
    IsTransition (a.toFrame.pullback φ h) b.toFrame δ →
      value (U := φ.left ⁻¹ᵁ U)
          ((((Scheme.Modules.pullbackPushforwardAdjunction φ.left).homEquiv _ _) β).app U ω)
          V' (h.trans fun _ hx => hV hx) b =
        δ * φ.left.appLE V.1 V'.1 h (value ω V hV a)

end AlgebraicGeometry
