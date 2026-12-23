/-
Sums of weights of the pullback tensored with a fixed module.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.ReindexTensor
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensor
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Totalisation
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Sums of weights of the pullback tensored with a fixed module

On every open `U` the sum of the weights of `φ⁺ M ⊗ P` is the tensor product of those of `M` on
`φ.base U` and of `P` on `U` over the functions on `φ.base U`, naturally in `M`.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.Map.pullTensorTotIso`
-/

open CategoryTheory CategoryTheory.Linear Opposite TensorProduct LaurentCoaction

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

open CategoryTheory.Linear.RightModule MonoidalCategory

variable {P' Q' : Type} [Preorder P'] [Preorder Q'] {Z : GradedRingDiagram P'}
  {X : GradedRingDiagram Q'}

namespace Map

variable (φ : Map Z X) (P : Z.Modules) (U : P')

/-- The sum of the weights of `P` on `U`, over the functions on `φ.base U`. -/
abbrev openFactor : ModuleCat.{0} (X.ring (φ.base U)) :=
  (ModuleCat.restrictScalars (φ.app U).toRingHom).obj ((totFunctor U).obj P)

/-- A sum of weights of `P` as an element of the factor. -/
def factorOf : Tot P U ≃+ φ.openFactor P U :=
  AddEquiv.refl (Tot P U)

theorem factorOf_smul (r : X.ring (φ.base U)) (w : Tot P U) :
    φ.factorOf P U (φ.app U r • w) = r • φ.factorOf P U w :=
  rfl

/-- A section of `P` of weight `j` as one of the bimodule. -/
def castSection (e j : ℤ) : P.obj.obj (⟨U, j⟩ : Z.Site) →ₗ[ℂ]
    φ.tensorSections P (⟨φ.base U, e⟩ : X.Site) (⟨U, e + j⟩ : Z.Site) :=
  LinearMap.codRestrict _ (P.obj.map (homComponent le_rfl j (e + j - e) 1)).hom
    fun _ hn => absurd le_rfl hn

theorem totOf_castSection (e j : ℤ) (p : P.obj.obj (⟨U, j⟩ : Z.Site)) :
    totOf P U (e + j - e) (φ.castSection P U e j p).1 = totOf P U j p := by
  refine Eq.trans ?_ (one_smul (Z.ring U) (totOf P U j p))
  refine Eq.trans ?_ (smul_totOf (show j + 0 = e + j - e by ring) (one_mem_piece U) p).symm
  exact totOf_map_eq rfl p _ _ (homComponent_coe le_rfl
    (by rw [show e + j - e - j = 0 by ring]; exact one_mem_piece U))

/-- A function of weight `k` on `Z` acts on the sections of the bimodule. -/
theorem smul_totOf_section {A : X.Site} {i i' k : ℤ} (hik : i + k = i') {a : Z.ring U}
    (ha : a ∈ Z.piece U k) (g : (⟨U, i⟩ : Z.Site) ⟶ ⟨U, i'⟩) (hg : g.1 = a)
    (q : φ.tensorSections P A (⟨U, i⟩ : Z.Site)) :
    a • totOf P U (i - A.wt) q.1 = totOf P U (i' - A.wt)
      (((φ.tensorBimoduleObj P A).obj.map g) q).1 := by
  refine (smul_totOf (show i - A.wt + k = i' - A.wt by rw [← hik]; ring) ha q.1).trans ?_
  exact totOf_map_eq rfl q.1 _ _ ((Site.shiftWeight_map_val _ g).trans hg).symm

/-- The pullback of a function of `X` acts as the bimodule does. -/
theorem smul_totOf_pull {A' A : X.Site} (f : A' ⟶ A) (hA : A.pos ≤ φ.base U) {i : ℤ}
    (q : φ.tensorSections P A (⟨U, i⟩ : Z.Site)) :
    φ.app U (X.res hA f.1) • totOf P U (i - A.wt) q.1 = totOf P U (i - A'.wt)
      (((φ.tensorBimodule P).map f.op).hom.app ⟨U, i⟩ q).1 := by
  refine (smul_totOf (show i - A.wt + (A.wt - A'.wt) = i - A'.wt by ring)
    (φ.app_mem_piece (res_mem_piece hA f.2.1)) q.1).trans ?_
  exact totOf_map_eq rfl q.1 _ _ (φ.pullFun_of_le f hA).symm

variable (M : X.Modules)

/-- The tensor of a section with sections of the bimodule depends only on the latter's value. -/
theorem totOf_tensorMk_congr {A : X.Site} {i i' : ℤ} (hi : i = i') (x : M.obj.obj A)
    (q : φ.tensorSections P A (⟨U, i⟩ : Z.Site)) (q' : φ.tensorSections P A (⟨U, i'⟩ : Z.Site))
    (h : totOf P U (i - A.wt) q.1 = totOf P U (i' - A.wt) q'.1) :
    totOf ((φ.pullTensor P).obj M) U i
        (tensorMk (φ.tensorBimodule P) M A ⟨U, i⟩ (x ⊗ₜ q)) =
      totOf ((φ.pullTensor P).obj M) U i'
        (tensorMk (φ.tensorBimodule P) M A ⟨U, i'⟩ (x ⊗ₜ q')) := by
  subst hi
  obtain rfl : q = q' := Subtype.ext
    (DirectSum.of_injective (β := fun d : ℤ => P.obj.obj (⟨U, d⟩ : Z.Site)) (i - A.wt) h)
  rfl

/-- The tensor of sections of pure weight. -/
def pairAt (e j : ℤ) : M.obj.obj (⟨φ.base U, e⟩ : X.Site) →ₗ[ℂ]
    P.obj.obj (⟨U, j⟩ : Z.Site) →ₗ[ℂ] Tot ((φ.pullTensor P).obj M) U :=
  ((TensorProduct.mk ℂ _ _).compr₂ (totOf ((φ.pullTensor P).obj M) U (e + j) ∘ₗ
    tensorMk (φ.tensorBimodule P) M ⟨φ.base U, e⟩ ⟨U, e + j⟩)).compl₂ (φ.castSection P U e j)

open scoped Classical in
/-- The tensor of sections. -/
def pairTot : Tot M (φ.base U) →ₗ[ℂ] Tot P U →ₗ[ℂ] Tot ((φ.pullTensor P).obj M) U :=
  DirectSum.toModule ℂ ℤ _ fun e =>
    (DirectSum.toModule ℂ ℤ _ fun j => (φ.pairAt P U M e j).flip).flip

theorem pairTot_totOf (e j : ℤ) (x : M.obj.obj (⟨φ.base U, e⟩ : X.Site))
    (p : P.obj.obj (⟨U, j⟩ : Z.Site)) :
    φ.pairTot P U M (totOf M (φ.base U) e x) (totOf P U j p) =
      totOf ((φ.pullTensor P).obj M) U (e + j) (tensorMk (φ.tensorBimodule P) M ⟨φ.base U, e⟩
        ⟨U, e + j⟩ (x ⊗ₜ φ.castSection P U e j p)) := by
  classical
  rw [pairTot]
  erw [DirectSum.toModule_lof]
  rw [LinearMap.flip_apply]
  erw [DirectSum.toModule_lof]
  rfl

/-- The value at sections of pure weight, read in any weight of their sum. -/
theorem pairTot_eq (e i : ℤ) (x : M.obj.obj (⟨φ.base U, e⟩ : X.Site))
    (q : φ.tensorSections P (⟨φ.base U, e⟩ : X.Site) (⟨U, i⟩ : Z.Site)) :
    φ.pairTot P U M (totOf M (φ.base U) e x) (totOf P U (i - e) q.1) =
      totOf ((φ.pullTensor P).obj M) U i
        (tensorMk (φ.tensorBimodule P) M ⟨φ.base U, e⟩ ⟨U, i⟩ (x ⊗ₜ q)) :=
  (φ.pairTot_totOf P U M e (i - e) x q.1).trans (φ.totOf_tensorMk_congr P U M (by ring) x _ q
    (φ.totOf_castSection P U e (i - e) q.1))

/-- A function of `Z` acts on the second factor. -/
theorem pairTot_smul_right (s : Z.ring U) (z : Tot M (φ.base U)) (w : Tot P U) :
    φ.pairTot P U M z (s • w) = s • φ.pairTot P U M z w := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, smul_add, hz, hz']
  | of e x =>
    induction w using DirectSum.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [smul_add, map_add, hw, hw']
    | of j p =>
      induction s using piece_induction with
      | hadd a b ha hb => simp only [add_smul, map_add, ha, hb]
      | hpiece k a ha =>
        show φ.pairTot P U M (totOf M _ e x) (a • totOf P U j p) =
          a • φ.pairTot P U M (totOf M _ e x) (totOf P U j p)
        rw [smul_totOf rfl ha, pairTot_totOf, pairTot_totOf, smul_totOf rfl ha]
        refine Eq.trans ?_ (congrArg (totOf _ U (e + j + k))
          (obj_map_tensorMk (φ.tensorBimodule P) M _ _ x _)).symm
        refine φ.totOf_tensorMk_congr P U M (add_assoc e j k).symm x _ _ ?_
        refine (φ.totOf_castSection P U e (j + k) _).trans ?_
        refine (smul_totOf rfl ha p).symm.trans ?_
        rw [← φ.totOf_castSection P U e j p]
        exact φ.smul_totOf_section P U (A := (⟨φ.base U, e⟩ : X.Site)) rfl ha _ rfl _

/-- A function of `X` moves from the first factor to the second. -/
theorem pairTot_smul_left (r : X.ring (φ.base U)) (z : Tot M (φ.base U)) (w : Tot P U) :
    φ.pairTot P U M (r • z) w = φ.pairTot P U M z (φ.app U r • w) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [smul_add, map_add, LinearMap.add_apply, hz, hz']
  | of e x =>
    induction w using DirectSum.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [smul_add, map_add, hw, hw']
    | of j p =>
      induction r using piece_induction with
      | hadd a b ha hb => simp only [add_smul, map_add, LinearMap.add_apply, ha, hb]
      | hpiece k a ha =>
        show φ.pairTot P U M (a • totOf M _ e x) (totOf P U j p) =
          φ.pairTot P U M (totOf M _ e x) (φ.app U a • totOf P U j p)
        rw [smul_totOf rfl ha, smul_totOf rfl (φ.app_mem_piece ha), pairTot_totOf, pairTot_totOf]
        let g : (⟨φ.base U, e⟩ : X.Site) ⟶ ⟨φ.base U, e + k⟩ :=
          Site.homMk le_rfl (show a ∈ X.piece (φ.base U) (e + k - e) by
            rwa [add_sub_cancel_left])
        let q := φ.castSection P U (e + k) j p
        let q' : φ.tensorSections P (⟨φ.base U, e⟩ : X.Site) (⟨U, e + k + j⟩ : Z.Site) :=
          ((φ.tensorBimodule P).map g.op).hom.app ⟨U, e + k + j⟩ q
        refine (congrArg (totOf _ U (e + k + j))
          (tensorMk_balanced (φ.tensorBimodule P) M g (⟨U, e + k + j⟩ : Z.Site) x q)).symm.trans ?_
        refine φ.totOf_tensorMk_congr P U M (show e + k + j = e + (j + k) by ring) x q' _ ?_
        refine Eq.trans ?_ (φ.totOf_castSection P U e (j + k) _).symm
        refine Eq.trans ?_ (smul_totOf rfl (φ.app_mem_piece ha) p)
        refine (φ.smul_totOf_pull P U g le_rfl q).symm.trans ?_
        exact congrArg₂ (fun (r : X.ring (φ.base U)) w => φ.app U r • w) (X.res_self _ a)
          (φ.totOf_castSection P U (e + k) j p)

/-- The map from the tensor product. -/
def tensorToPull :
    Tot M (φ.base U) ⊗[X.ring (φ.base U)] φ.openFactor P U →+
      Tot ((φ.pullTensor P).obj M) U :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk'
      (fun z => (φ.pairTot P U M z).toAddMonoidHom.comp (φ.factorOf P U).symm.toAddMonoidHom)
      fun z z' => AddMonoidHom.ext fun w =>
        LinearMap.congr_fun (map_add (φ.pairTot P U M) z z') ((φ.factorOf P U).symm w))
    fun r z w => φ.pairTot_smul_left P U M r z ((φ.factorOf P U).symm w)

theorem tensorToPull_tmul (z : Tot M (φ.base U)) (w : Tot P U) :
    φ.tensorToPull P U M (z ⊗ₜ[X.ring (φ.base U)] φ.factorOf P U w) =
      φ.pairTot P U M z w :=
  rfl

open scoped Classical in
/-- The inverse on the tensors of sections. -/
def splitValue (i : ℤ) (A : X.Site) : M.obj.obj A →ₗ[ℂ]
    φ.tensorSections P A (⟨U, i⟩ : Z.Site) →ₗ[ℂ]
      Tot M (φ.base U) ⊗[X.ring (φ.base U)] φ.openFactor P U :=
  if h : A.pos ≤ φ.base U then
    LinearMap.mk₂ ℂ (fun x q => totRes M h (totOf M A.pos A.wt x) ⊗ₜ[X.ring (φ.base U)]
        φ.factorOf P U (totOf P U (i - A.wt) q.1))
      (fun x x' q => by rw [map_add, map_add, TensorProduct.add_tmul])
      (fun c x q => by
        rw [map_smul]
        rw [← algebraMap_smul (X.ring A.pos) c (totOf M A.pos A.wt x), map_smulₛₗ,
          ← TensorProduct.smul_tmul']
        exact (congrArg (· • _) (AlgHom.commutes (X.res h) c)).trans (algebraMap_smul _ _ _))
      (fun x q q' => by
        rw [← TensorProduct.tmul_add]
        exact congrArg (fun w => _ ⊗ₜ[X.ring (φ.base U)] φ.factorOf P U w)
          (map_add (totOf P U _) q.1 q'.1))
      fun c x q => by
        rw [← algebraMap_smul (X.ring (φ.base U)) c (_ ⊗ₜ[X.ring (φ.base U)] _),
          ← TensorProduct.tmul_smul, ← factorOf_smul, AlgHom.commutes, algebraMap_smul]
        exact congrArg (fun w => _ ⊗ₜ[X.ring (φ.base U)] φ.factorOf P U w)
          (map_smul (totOf P U (i - A.wt)) c q.1)
  else 0

theorem splitValue_of_le {i : ℤ} {A : X.Site} (h : A.pos ≤ φ.base U) (x : M.obj.obj A)
    (q : φ.tensorSections P A (⟨U, i⟩ : Z.Site)) :
    φ.splitValue P U M i A x q = totRes M h (totOf M A.pos A.wt x) ⊗ₜ[X.ring (φ.base U)]
      φ.factorOf P U (totOf P U (i - A.wt) q.1) := by
  rw [splitValue, dif_pos h]
  rfl

theorem splitValue_balanced (i : ℤ) {A' A : X.Site} (f : A' ⟶ A) (x : M.obj.obj A')
    (q : φ.tensorSections P A (⟨U, i⟩ : Z.Site)) :
    φ.splitValue P U M i A (M.obj.map f x) q = φ.splitValue P U M i A' x
      (((φ.tensorBimodule P).map f.op).hom.app ⟨U, i⟩ q) := by
  by_cases hA : A.pos ≤ φ.base U
  swap
  · obtain rfl : q = 0 := Subtype.ext (q.2 hA)
    exact (map_zero _).trans (((congrArg (φ.splitValue P U M i A' x) (map_zero _)).trans
      (map_zero _)).symm)
  by_cases h1 : A'.pos ≤ A.pos
  swap
  · obtain rfl : f = 0 := Subtype.ext (f.2.2 h1)
    rw [show (φ.tensorBimodule P).map (0 : A' ⟶ A).op = 0 from
      ObjectProperty.hom_ext _ (NatTrans.ext (funext fun B => ModuleCat.hom_ext
        (LinearMap.ext fun p => Subtype.ext <| by
          show P.obj.map (φ.pullArrow (0 : A' ⟶ A) B) p.1 = 0
          rw [show φ.pullArrow (0 : A' ⟶ A) B = 0 from Subtype.ext <| by
            show φ.pullFun (0 : A' ⟶ A) B.pos = 0
            rw [Map.pullFun]
            split_ifs
            · exact (congrArg _ (map_zero _)).trans (map_zero _)
            · rfl, Functor.map_zero]
          rfl))), Functor.map_zero]
    exact (LinearMap.congr_fun (map_zero _) q).trans
      (map_zero (φ.splitValue P U M i A' x)).symm
  refine (φ.splitValue_of_le P U M hA _ q).trans
    (Eq.trans ?_ (φ.splitValue_of_le P U M (h1.trans hA) x _).symm)
  have hx : totRes M hA (totOf M A.pos A.wt (M.obj.map f x)) =
      X.res hA f.1 • totRes M (h1.trans hA) (totOf M A'.pos A'.wt x) := by
    rw [← smul_totRes_totOf h1 f x, map_smulₛₗ, totRes_trans]
    rfl
  rw [hx, TensorProduct.smul_tmul, ← factorOf_smul]
  exact congrArg (fun w => _ ⊗ₜ[X.ring (φ.base U)] φ.factorOf P U w)
    (φ.smul_totOf_pull P U f hA q)

open scoped Classical in
/-- The inverse. -/
def splitTot : Tot ((φ.pullTensor P).obj M) U →ₗ[ℂ]
    Tot M (φ.base U) ⊗[X.ring (φ.base U)] φ.openFactor P U :=
  DirectSum.toModule ℂ ℤ _ fun i => descValue (φ.tensorBimodule P) (φ.splitValue P U M i)
    fun f x q => φ.splitValue_balanced P U M i f x q

theorem splitTot_tensorMk (i : ℤ) (A : X.Site) (x : M.obj.obj A)
    (q : φ.tensorSections P A (⟨U, i⟩ : Z.Site)) :
    φ.splitTot P U M (totOf _ U i (tensorMk (φ.tensorBimodule P) M A ⟨U, i⟩ (x ⊗ₜ q))) =
      φ.splitValue P U M i A x q := by
  classical
  exact (DirectSum.toModule_lof ℂ (M := fun i : ℤ =>
    ((φ.pullTensor P).obj M).obj.obj (⟨U, i⟩ : Z.Site))
    (φ := fun i => descValue (φ.tensorBimodule P) (φ.splitValue P U M i)
      fun f x q => φ.splitValue_balanced P U M i f x q) i _).trans
    (descValue_tensorMk (φ.tensorBimodule P) (φ.splitValue P U M i)
      (fun f x q => φ.splitValue_balanced P U M i f x q) A x q)

theorem splitTot_tensorToPull
    (t : Tot M (φ.base U) ⊗[X.ring (φ.base U)] φ.openFactor P U) :
    φ.splitTot P U M (φ.tensorToPull P U M t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add t t' ht ht' => rw [map_add, map_add, ht, ht']
  | tmul z w =>
    obtain ⟨w, rfl⟩ := (φ.factorOf P U).surjective w
    rw [tensorToPull_tmul]
    induction z using DirectSum.induction_on with
    | zero => rw [map_zero, LinearMap.zero_apply, map_zero, TensorProduct.zero_tmul]
    | add z z' hz hz' =>
      rw [map_add, LinearMap.add_apply, map_add, hz, hz', TensorProduct.add_tmul]
    | of e x =>
      induction w using DirectSum.induction_on with
      | zero => simp only [map_zero, TensorProduct.tmul_zero]
      | add w w' hw hw' => simp only [map_add, hw, hw', TensorProduct.tmul_add]
      | of j p =>
        show φ.splitTot P U M (φ.pairTot P U M (totOf M _ e x) (totOf P U j p)) = _
        rw [φ.pairTot_totOf, φ.splitTot_tensorMk, φ.splitValue_of_le P U M le_rfl, totRes_self]
        exact congrArg (fun v => totOf M (φ.base U) e x ⊗ₜ[X.ring (φ.base U)] φ.factorOf P U v)
          (φ.totOf_castSection P U e j p)

theorem tensorToPull_splitTot (z : Tot ((φ.pullTensor P).obj M) U) :
    φ.tensorToPull P U M (φ.splitTot P U M z) = z := by
  classical
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']
  | of i t =>
    induction t using tensorValue_induction with
    | zero =>
      show φ.tensorToPull P U M (φ.splitTot P U M (totOf _ U i 0)) = totOf _ U i 0
      rw [map_zero, map_zero, map_zero]
    | add t t' ht ht' =>
      change φ.tensorToPull P U M (φ.splitTot P U M (totOf _ U i t)) = totOf _ U i t at ht
      change φ.tensorToPull P U M (φ.splitTot P U M (totOf _ U i t')) = totOf _ U i t' at ht'
      show φ.tensorToPull P U M (φ.splitTot P U M (totOf _ U i (t + t'))) = totOf _ U i (t + t')
      rw [map_add, map_add, map_add, ht, ht']
    | tmul A x q =>
        show φ.tensorToPull P U M (φ.splitTot P U M (totOf _ U i
          (tensorMk (φ.tensorBimodule P) M A ⟨U, i⟩ (x ⊗ₜ q)))) =
          totOf _ U i (tensorMk (φ.tensorBimodule P) M A ⟨U, i⟩ (x ⊗ₜ q))
        change φ.tensorSections P A (⟨U, i⟩ : Z.Site) at q
        rw [φ.splitTot_tensorMk]
        by_cases hA : A.pos ≤ φ.base U
        swap
        · obtain rfl : q = 0 := Subtype.ext (q.2 hA)
          refine ((congrArg (φ.tensorToPull P U M) (map_zero (φ.splitValue P U M i A x))).trans
            (map_zero _)).trans ?_
          exact ((congrArg (fun v => totOf _ U i (tensorMk (φ.tensorBimodule P) M A ⟨U, i⟩ v))
            (TensorProduct.tmul_zero _ x)).trans ((congrArg (totOf _ U i) (map_zero _)).trans
              (map_zero _))).symm
        rw [φ.splitValue_of_le P U M hA, φ.tensorToPull_tmul,
          show totRes M hA (totOf M A.pos A.wt x) =
            totOf M (φ.base U) A.wt (M.obj.map (homComponent hA A.wt A.wt 1) x) from
          DirectSum.toModule_lof _ _ _]
        let q' : φ.tensorSections P (⟨φ.base U, A.wt⟩ : X.Site) (⟨U, i⟩ : Z.Site) :=
          ⟨q.1, fun hn => absurd le_rfl hn⟩
        refine (φ.pairTot_eq P U M A.wt i _ q').trans ?_
        refine congrArg (totOf _ U i)
          ((tensorMk_balanced (φ.tensorBimodule P) M _ _ x q').symm.trans ?_)
        refine congrArg (fun w => tensorMk (φ.tensorBimodule P) M A ⟨U, i⟩ (x ⊗ₜ w))
          (Subtype.ext ?_)
        show P.obj.map (φ.pullArrow (homComponent hA A.wt A.wt 1) ⟨U, i⟩) q.1 = q.1
        rw [show φ.pullArrow (homComponent hA A.wt A.wt 1) (⟨U, i⟩ : Z.Site) = 𝟙 _ from
          Subtype.ext <| by
            rw [pullArrow_coe, φ.pullFun_of_le _ le_rfl, homComponent_coe hA
              (by rw [sub_self]; exact one_mem_piece _), map_one, map_one]
            rfl, P.obj.map_id]
        rfl

/-- The tensor product of the sums of weights, as that of the pullback. -/
def pullTensorTotEquiv :
    (Tot M (φ.base U) ⊗[X.ring (φ.base U)] φ.openFactor P U) ≃ₗ[X.ring (φ.base U)]
      (ModuleCat.restrictScalars (φ.app U).toRingHom).obj
        ((totFunctor U).obj ((φ.pullTensor P).obj M)) :=
  AddEquiv.toLinearEquiv
    { toFun := φ.tensorToPull P U M
      invFun := φ.splitTot P U M
      left_inv := φ.splitTot_tensorToPull P U M
      right_inv := φ.tensorToPull_splitTot P U M
      map_add' := map_add _ }
    fun r t => by
      show φ.tensorToPull P U M (r • t) = φ.app U r • φ.tensorToPull P U M t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [smul_add, map_add, ht, ht']
      | tmul z w =>
        obtain ⟨w, rfl⟩ := (φ.factorOf P U).surjective w
        rw [TensorProduct.smul_tmul', tensorToPull_tmul, tensorToPull_tmul, pairTot_smul_left,
          pairTot_smul_right]

/-- **The sum of the weights of `φ⁺ M ⊗ P` on an open** is the tensor product of those of `M` and
of `P`, naturally in `M`. -/
def pullTensorTotIso :
    totFunctor (φ.base U) ⋙ tensorRight (φ.openFactor P U) ≅
      φ.pullTensor P ⋙ totFunctor U ⋙ ModuleCat.restrictScalars (φ.app U).toRingHom :=
  NatIso.ofComponents (fun M => (φ.pullTensorTotEquiv P U M).toModuleIso)
    fun {M N} χ => ModuleCat.MonoidalCategory.tensor_ext fun z w => by
      obtain ⟨w, rfl⟩ := (φ.factorOf P U).surjective w
      change Tot M (φ.base U) at z
      show φ.pairTot P U N (totMap (φ.base U) χ z) w =
        totMap U ((φ.pullTensor P).map χ) (φ.pairTot P U M z w)
      induction z using DirectSum.induction_on with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
      | of e x =>
        induction w using DirectSum.induction_on with
        | zero => simp
        | add w w' hw hw' => simp only [map_add, hw, hw']
        | of j p =>
          show φ.pairTot P U N (totMapLin _ χ (totOf M _ e x)) (totOf P U j p) =
            totMapLin U _ (φ.pairTot P U M (totOf M _ e x) (totOf P U j p))
          rw [totMapLin_totOf, pairTot_totOf, pairTot_totOf, totMapLin_totOf]
          exact congrArg (totOf _ U (e + j)) (tensorMk_map (φ.tensorBimodule P) χ _ _ x _).symm

end Map

end AlgebraicGeometry.GradedRingDiagram

end
