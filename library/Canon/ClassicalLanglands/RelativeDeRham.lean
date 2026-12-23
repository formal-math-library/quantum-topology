import Canon.ClassicalLanglands.ConstantAlongFibres
import Canon.ClassicalLanglands.RelativeForms
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The relative de Rham complex of a module with connection

For `p : Z ⟶ X`, `q : Z ⟶ S` and an `O_Z`-module with an integrable connection along `p`, linear
over `q`, the forms along `X` with values in the module form a complex whose differential is
linear over the functions pulled back from `S`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

namespace DeRhamForm

variable {A A' : Type*} [CommRing A] [CommRing A'] {L L' : Type*} [LieRing L] [LieRing L']
  [Module A L] [Module A' L'] [LieRingModule L A] [LieRingModule L' A']
  [LieRinehartRing A L] [LieRinehartRing A' L'] {N N' : Type*} [AddCommGroup N] [AddCommGroup N']
  [Module A N] [Module A' N'] [LieRingModule L N] [LieRingModule L' N']
  [IsFlatConnection A L N] [IsFlatConnection A' L' N'] (f : N →+ N') (g : L → L')
  (hg : ∀ x y, g ⁅x, y⁆ = ⁅g x, g y⁆) (hf : ∀ x n, f ⁅x, n⁆ = ⁅g x, f n⁆)

include hg hf

/-- Lie derivatives commute with a map of the values which commutes with the actions. -/
theorem lieDeriv_map : ∀ (i : ℕ) (x : L) (θ : L [⋀^Fin i]→ₗ[A] N)
    (θ' : L' [⋀^Fin i]→ₗ[A'] N'), (∀ v, f (θ v) = θ' fun j => g (v j)) →
    ∀ v, f (lieDeriv i x θ v) = lieDeriv i (g x) θ' fun j => g (v j)
  | 0, x, θ, θ', h, v => by
    rw [Subsingleton.elim v ![], Subsingleton.elim (fun j => g (![] j)) ![], lieDeriv_zero_apply,
      lieDeriv_zero_apply, hf, h, Subsingleton.elim (fun j => g (![] j)) ![]]
  | i + 1, x, θ, θ', h, v => by
    have hc : ∀ y w, f (θ.curryLeft y w) = θ'.curryLeft (g y) fun j => g (w j) := fun y w => by
      refine (h (Matrix.vecCons y w)).trans (congrArg θ' (funext fun j => ?_))
      refine j.cases ?_ fun j => ?_ <;> rfl
    have e₁ : lieDeriv (i + 1) x θ v = lieDeriv i x (θ.curryLeft (v 0)) (Fin.tail v) -
        θ.curryLeft ⁅x, v 0⁆ (Fin.tail v) := by
      rw [← AlternatingMap.sub_apply, ← curryLeft_lieDeriv]
      exact congrArg _ (Fin.cons_self_tail v).symm
    have e₂ : lieDeriv (i + 1) (g x) θ' (fun j => g (v j)) =
        lieDeriv i (g x) (θ'.curryLeft (g (v 0))) (fun j => g (Fin.tail v j)) -
          θ'.curryLeft ⁅g x, g (v 0)⁆ (fun j => g (Fin.tail v j)) := by
      rw [← AlternatingMap.sub_apply, ← curryLeft_lieDeriv]
      exact congrArg _ (Fin.cons_self_tail fun j => g (v j)).symm
    rw [e₁, e₂, map_sub, lieDeriv_map i x _ _ (hc (v 0)), hc, hg]

/-- The de Rham differential commutes with a map of the values which commutes with the actions. -/
theorem diff_map : ∀ (i : ℕ) (θ : L [⋀^Fin i]→ₗ[A] N) (θ' : L' [⋀^Fin i]→ₗ[A'] N'),
    (∀ v, f (θ v) = θ' fun j => g (v j)) →
    ∀ v, f (diff i θ v) = diff i θ' fun j => g (v j)
  | 0, θ, θ', h, v => by
    have e₁ : diff 0 θ v = lieDeriv 0 (v 0) θ (Fin.tail v) := by
      rw [← curryLeft_diff_zero]
      exact congrArg _ (Fin.cons_self_tail v).symm
    have e₂ : diff 0 θ' (fun j => g (v j)) = lieDeriv 0 (g (v 0)) θ' fun j => g (Fin.tail v j) := by
      rw [← curryLeft_diff_zero]
      exact congrArg _ (Fin.cons_self_tail fun j => g (v j)).symm
    rw [e₁, e₂, lieDeriv_map f g hg hf 0 _ θ θ' h]
  | i + 1, θ, θ', h, v => by
    have hc : ∀ y w, f (θ.curryLeft y w) = θ'.curryLeft (g y) fun j => g (w j) := fun y w => by
      refine (h (Matrix.vecCons y w)).trans (congrArg θ' (funext fun j => ?_))
      refine j.cases ?_ fun j => ?_ <;> rfl
    have e₁ : diff (i + 1) θ v = lieDeriv (i + 1) (v 0) θ (Fin.tail v) -
        diff i (θ.curryLeft (v 0)) (Fin.tail v) := by
      rw [← AlternatingMap.sub_apply, ← curryLeft_diff]
      exact congrArg _ (Fin.cons_self_tail v).symm
    have e₂ : diff (i + 1) θ' (fun j => g (v j)) =
        lieDeriv (i + 1) (g (v 0)) θ' (fun j => g (Fin.tail v j)) -
          diff i (θ'.curryLeft (g (v 0))) (fun j => g (Fin.tail v j)) := by
      rw [← AlternatingMap.sub_apply, ← curryLeft_diff]
      exact congrArg _ (Fin.cons_self_tail fun j => g (v j)).symm
    rw [e₁, e₂, map_sub, lieDeriv_map f g hg hf (i + 1) _ θ θ' h, diff_map i _ _ (hc (v 0))]

end DeRhamForm

variable {k : Type u} [CommRing k] {X Z S : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

namespace ConnectionAlong

variable {p : Z ⟶ X} {q : Z ⟶ S} {N N' : Z.left.Modules} (C : ConnectionAlong p q N)
  (C' : ConnectionAlong p q N')

/-- The covariant derivative is linear over the functions locally pulled back from `S`. -/
lemma act_pulledBack {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
    (v : vectorFields X U) {c : Γ(Z.left, V)} (hc : IsPulledBack q.left c) (s : Γ(N, V)) :
    C.act h v (c • s) = c • C.act h v s := by
  choose W V' hV hW hz r hr using fun z : V => hc z z.2
  refine TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf _).obj N) V' V
    (fun z => homOfLE (hV z)) (fun z hz' => Opens.mem_iSup.2 ⟨⟨z, hz'⟩, hz _⟩) _ _ fun z => ?_
  have e : ∀ t : Γ(N, V), restrictModuleSection N (hV z) (c • t) =
      pullSection q (hW z) (r z) • restrictModuleSection N (hV z) t := fun t =>
    (Scheme.Modules.map_smul N (homOfLE (hV z)) c t).trans
      (congrArg (fun a : Γ(Z.left, V' z) => a • restrictModuleSection N (hV z) t) (hr z))
  exact ((C.act_map h (hV z) v _).trans ((congrArg (C.act _ v) (e s)).trans
    ((C.act_const _ (hW z) (r z) v _).trans (congrArg (_ • ·) (C.act_map h (hV z) v s).symm)))).trans
    (e _).symm

/-- The differential of a form on one domain. -/
def formDiffAt (i : ℕ) {V : Z.left.Opens} (D : FormDomain p V) :
    (vectorFields X D.base [⋀^Fin i]→ₗ[Γ(X.left, D.base)] PullSections p N D.le_preimage) →+
      (vectorFields X D.base [⋀^Fin (i + 1)]→ₗ[Γ(X.left, D.base)]
        PullSections p N D.le_preimage) :=
  letI : LieRingModule (vectorFields X D.base) (PullSections p N D.le_preimage) :=
    C.lieRingModule D.le_preimage
  haveI : IsFlatConnection Γ(X.left, D.base) (vectorFields X D.base)
    (PullSections p N D.le_preimage) := C.isFlatConnection D.le_preimage
  DeRhamForm.diff i

lemma formDiffAt_map (i : ℕ) {V V' : Z.left.Opens} (D : FormDomain p V) (D' : FormDomain p V')
    (f : PullSections p N D.le_preimage →+ PullSections p N' D'.le_preimage)
    (g : vectorFields X D.base → vectorFields X D'.base) (hg : ∀ x y, g ⁅x, y⁆ = ⁅g x, g y⁆)
    (hf : ∀ x n, f (C.act D.le_preimage x n) = C'.act D'.le_preimage (g x) (f n))
    (θ θ') (h : ∀ v, f (θ v) = θ' fun j => g (v j)) (v) :
    f (C.formDiffAt i D θ v) = C'.formDiffAt i D' θ' fun j => g (v j) :=
  letI : LieRingModule (vectorFields X D.base) (PullSections p N D.le_preimage) :=
    C.lieRingModule D.le_preimage
  haveI : IsFlatConnection Γ(X.left, D.base) (vectorFields X D.base)
    (PullSections p N D.le_preimage) := C.isFlatConnection D.le_preimage
  letI : LieRingModule (vectorFields X D'.base) (PullSections p N' D'.le_preimage) :=
    C'.lieRingModule D'.le_preimage
  haveI : IsFlatConnection Γ(X.left, D'.base) (vectorFields X D'.base)
    (PullSections p N' D'.le_preimage) := C'.isFlatConnection D'.le_preimage
  DeRhamForm.diff_map f g hg hf i θ θ' h v

lemma formDiffAt_formDiffAt (i : ℕ) {V : Z.left.Opens} (D : FormDomain p V) (θ) :
    C.formDiffAt (i + 1) D (C.formDiffAt i D θ) = 0 :=
  letI : LieRingModule (vectorFields X D.base) (PullSections p N D.le_preimage) :=
    C.lieRingModule D.le_preimage
  haveI : IsFlatConnection Γ(X.left, D.base) (vectorFields X D.base)
    (PullSections p N D.le_preimage) := C.isFlatConnection D.le_preimage
  DeRhamForm.diff_diff i θ

/-- The differential of forms on an open. -/
def formDiff (i : ℕ) (V : Z.left.Opens) :
    RelativeForm p N i V →+ RelativeForm p N (i + 1) V :=
  AddMonoidHom.mk' (fun η => ⟨fun D => C.formDiffAt i D (η.eval D), fun D D' hb hd v =>
    formDiffAt_map C C i D D' (PullSections.res D'.le_preimage hd) (restrictVectorField hb)
      (restrictVectorField_lie hb)
      (fun x n => (C.act_map D.le_preimage hd x n).trans
        (C.act_restrict hb D'.le_preimage x (restrictModuleSection N hd n)).symm)
      (η.eval D) (η.eval D') (η.res_eval D D' hb hd) v⟩)
    fun η θ => RelativeForm.ext fun D v =>
      DFunLike.congr_fun (map_add (C.formDiffAt i D) (η.eval D) (θ.eval D)) v

lemma eval_formDiff (i : ℕ) {V : Z.left.Opens} (η : RelativeForm p N i V) (D : FormDomain p V) :
    (C.formDiff i V η).eval D = C.formDiffAt i D (η.eval D) := rfl

lemma formDiff_formDiff (i : ℕ) {V : Z.left.Opens} (η : RelativeForm p N i V) :
    C.formDiff (i + 1) V (C.formDiff i V η) = 0 :=
  RelativeForm.ext fun D v => DFunLike.congr_fun (C.formDiffAt_formDiffAt i D (η.eval D)) v

lemma formDiff_smul (i : ℕ) {V : Z.left.Opens} {c : Γ(Z.left, V)} (hc : IsPulledBack q.left c)
    (η : RelativeForm p N i V) : C.formDiff i V (c • η) = c • C.formDiff i V η :=
  RelativeForm.ext fun D v => (formDiffAt_map C C i D D
    (DistribSMul.toAddMonoidHom (PullSections p N D.le_preimage)
      (Z.left.presheaf.map (homOfLE D.le).op c)) id (fun _ _ => rfl)
    (fun x n => (C.act_pulledBack D.le_preimage x (isPulledBack_restrict q.left D.le hc) n).symm)
    (η.eval D) ((c • η).eval D) (fun _ => rfl) v).symm

variable (p N) in
/-- The forms of degree `i`, as modules over the functions pulled back from `S`. -/
abbrev formsModule (q : Z ⟶ S) (i : ℕ) : SheafOfModules.{u} (pulledBackSheaf q.left) :=
  (SheafOfModules.restrictScalars (pulledBackInclusion q.left)).obj ((relativeForms p i).obj N)

/-- The differential as a map of sheaves, linear over the functions pulled back from `S`. -/
def deRhamDifferential (i : ℕ) : formsModule p N q i ⟶ formsModule p N q (i + 1) :=
  ⟨PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom (C.formDiff i V.unop)
      naturality := fun _ _ _ => rfl }
    fun V (c : pulledBackSubring q.left V.unop) (η : RelativeForm p N i V.unop) =>
      C.formDiff_smul i c.2 η⟩

/-- The relative de Rham complex in degrees `0, 1, …`. -/
def deRhamComplexNat : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℕ :=
  CochainComplex.of (formsModule p N q) C.deRhamDifferential fun i =>
    SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V =>
      ModuleCat.hom_ext (LinearMap.ext fun η => C.formDiff_formDiff i (V := V.unop) η))

/-- The de Rham complex relative to `S` of an `O_Z`-module with an integrable connection along
`p : Z ⟶ X`, linear over `q : Z ⟶ S`, as a complex of sheaves of modules over the functions
pulled back from `S`: the `i`-forms along `X` are in degree `i - n`.

See more: standard textbooks
Convention: for `X` smooth of dimension `n` the top forms are in degree `0`. -/
def relativeDeRhamComplex (n : ℕ) :
    CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ :=
  C.deRhamComplexNat.extend (ComplexShape.embeddingUpIntGE (-(n : ℤ)))

/-- The map of de Rham complexes induced by a horizontal map. -/
def deRhamMapNat (φ : N ⟶ N') (hφ : ∀ {U : X.left.Opens} {V : Z.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U) (v : vectorFields X U) (s : Γ(N, V)),
      (φ.app V).hom (C.act h v s) = C'.act h v ((φ.app V).hom s)) :
    C.deRhamComplexNat ⟶ C'.deRhamComplexNat where
  f i := (SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
    ((relativeForms p i).map φ)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [show C.deRhamComplexNat.d i (i + 1) = C.deRhamDifferential i from CochainComplex.of_d ..,
      show C'.deRhamComplexNat.d i (i + 1) = C'.deRhamDifferential i from CochainComplex.of_d ..]
    exact SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
      (LinearMap.ext fun (η : RelativeForm p N i V.unop) => RelativeForm.ext fun D v =>
        (formDiffAt_map C C' i D D (PullSections.map φ D.le_preimage).toAddMonoidHom id
          (fun _ _ => rfl) (fun x n => hφ D.le_preimage x n) (η.eval D)
          ((RelativeForm.mapValues φ η).eval D) (fun _ => rfl) v).symm))

/-- The map of relative de Rham complexes induced by a map of modules which commutes with the
connections: in each degree it composes the forms with the map.

See more: standard textbooks -/
def relativeDeRhamMap (n : ℕ) (φ : N ⟶ N') (hφ : ∀ {U : X.left.Opens} {V : Z.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U) (v : vectorFields X U) (s : Γ(N, V)),
      (φ.app V).hom (C.act h v s) = C'.act h v ((φ.app V).hom s)) :
    C.relativeDeRhamComplex n ⟶ C'.relativeDeRhamComplex n :=
  HomologicalComplex.extendMap (C.deRhamMapNat C' φ hφ) _

end ConnectionAlong

end ClassicalLanglands
