/-
External products of equivariant sheaves.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Totalisation
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# External products

The external product of a module `M` on `X` and a module `N` on `Y` is the module on the product
whose sections of weight `k` on `U × V` are the sums of tensors `x ⊗ y` of sections of `M` on `U`
and of `N` on `V` with weights adding up to `k`, a product of functions acting factor by factor.

## Main definitions

* `GradedRingDiagram.externalProduct`: the bifunctor `(M, N) ↦ M ⊠ N`.
-/

open CategoryTheory DirectSum TensorProduct LaurentCoaction LaurentPolynomial

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- A linear map sends the functions of weight `d` on a product into a submodule if it sends
products of functions with weights adding up to `d` there. -/
theorem apply_mem_of_mem_prodPiece {W : Type*} [AddCommGroup W] [Module ℂ W] {U : P × Q}
    (L : X.ring U.1 ⊗[ℂ] Y.ring U.2 →ₗ[ℂ] W) (S : Submodule ℂ W) {d : ℤ}
    (h : ∀ i j, i + j = d → ∀ a ∈ X.piece U.1 i, ∀ b ∈ Y.piece U.2 j, L (a ⊗ₜ b) ∈ S)
    {s : X.ring U.1 ⊗[ℂ] Y.ring U.2} (hs : s ∈ (X.prod Y).piece U d) : L s ∈ S := by
  suffices hall : ∀ t : X.ring U.1 ⊗[ℂ] Y.ring U.2, L ((prodCoaction X Y U t).coeff d) ∈ S by
    have h1 : (prodCoaction X Y U s).coeff d = s := by
      rw [show prodCoaction X Y U s = C s * T d from (mem_piece _).1 hs, coeff_C_mul_T, if_pos rfl]
    exact h1 ▸ hall s
  intro t
  induction t using prod_induction with
  | htmul i j a ha b hb =>
    rw [prodCoaction_tmul ha hb, coeff_C_mul_T]
    split_ifs with hd
    · exact h i j hd.symm a ha b hb
    · rw [map_zero]
      exact zero_mem _
  | hadd s t hs ht =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    exact add_mem hs ht

variable (M : X.Modules) (N : Y.Modules)

namespace External

/-- The tensor product of all sections on a product of opens. -/
abbrev PairTot (U : P × Q) : Type := Tot M U.1 ⊗[ℂ] Tot N U.2

/-- Functions on a product of opens act factor by factor. -/
def pairAct (U : P × Q) : X.ring U.1 ⊗[ℂ] Y.ring U.2 →ₗ[ℂ] Module.End ℂ (PairTot M N U) :=
  TensorProduct.homTensorHomMap (RingHom.id ℂ) _ _ _ _ ∘ₗ TensorProduct.map (act M U.1) (act N U.2)

theorem pairAct_tmul (U : P × Q) (a : X.ring U.1) (b : Y.ring U.2) :
    pairAct M N U (a ⊗ₜ b) = TensorProduct.map (act M U.1 a) (act N U.2 b) := by
  rw [pairAct, LinearMap.comp_apply, TensorProduct.map_tmul]
  exact TensorProduct.homTensorHomMap_apply _ _

theorem pairAct_one (U : P × Q) : pairAct M N U 1 = 1 := by
  rw [show (1 : X.ring U.1 ⊗[ℂ] Y.ring U.2) = 1 ⊗ₜ 1 from rfl, pairAct_tmul, act_one, act_one]
  exact TensorProduct.map_one

theorem pairAct_mul (U : P × Q) (s t : X.ring U.1 ⊗[ℂ] Y.ring U.2) :
    pairAct M N U (s * t) = pairAct M N U s * pairAct M N U t := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [add_mul, map_add, hs, hs']
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [mul_add, map_add, ht, ht']
    | tmul c e =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, pairAct_tmul, pairAct_tmul, pairAct_tmul, act_mul,
        act_mul]
      exact TensorProduct.map_mul _ _ _ _

/-- Restriction of sections, as a map of vector spaces. -/
def totResLin {U V : P} (h : U ≤ V) : Tot M U →ₗ[ℂ] Tot M V where
  toFun := totRes M h
  map_add' := map_add _
  map_smul' c z := by
    rw [← IsScalarTower.algebraMap_smul (X.ring U) c z, LinearMap.map_smulₛₗ, RingHom.id_apply]
    show X.res h (algebraMap ℂ _ c) • totRes M h z = c • totRes M h z
    rw [AlgHom.commutes, IsScalarTower.algebraMap_smul]

/-- Restriction of tensor products of sections. -/
def pairRes {U V : P × Q} (h : U ≤ V) : PairTot M N U →ₗ[ℂ] PairTot M N V :=
  TensorProduct.map (totResLin M h.1) (totResLin N h.2)

theorem pairRes_tmul {U V : P × Q} (h : U ≤ V) (x : Tot M U.1) (y : Tot N U.2) :
    pairRes M N h (x ⊗ₜ y) = totRes M h.1 x ⊗ₜ totRes N h.2 y :=
  TensorProduct.map_tmul _ _ _ _

theorem pairRes_pairAct {U V : P × Q} (h : U ≤ V) (s : X.ring U.1 ⊗[ℂ] Y.ring U.2)
    (z : PairTot M N U) :
    pairRes M N h (pairAct M N U s z) =
      pairAct M N V (Algebra.TensorProduct.map (X.res h.1) (Y.res h.2) s) (pairRes M N h z) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
  | tmul a b =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul x y =>
      rw [Algebra.TensorProduct.map_tmul, pairAct_tmul, pairAct_tmul, TensorProduct.map_tmul,
        pairRes_tmul, pairRes_tmul, TensorProduct.map_tmul]
      exact congrArg₂ (· ⊗ₜ ·) ((totRes M h.1).map_smulₛₗ a x) ((totRes N h.2).map_smulₛₗ b y)

/-- The sums of tensors of sections with weights adding up to the weight of `A`. -/
def weightPart (A : (X.prod Y).Site) : Submodule ℂ (PairTot M N A.pos) :=
  Submodule.span ℂ {z | ∃ (i j : ℤ) (x : M.obj.obj (⟨A.pos.1, i⟩ : X.Site))
    (y : N.obj.obj (⟨A.pos.2, j⟩ : Y.Site)),
    i + j = A.wt ∧ totOf M A.pos.1 i x ⊗ₜ[ℂ] totOf N A.pos.2 j y = z}

open scoped Classical in
/-- Restriction followed by the action of the function of a morphism. -/
def pairMap {A B : (X.prod Y).Site} (f : A ⟶ B) : PairTot M N A.pos →ₗ[ℂ] PairTot M N B.pos :=
  if h : A.pos ≤ B.pos then pairAct M N B.pos f.1 ∘ₗ pairRes M N h else 0

theorem pairMap_of_le {A B : (X.prod Y).Site} (f : A ⟶ B) (h : A.pos ≤ B.pos)
    (z : PairTot M N A.pos) : pairMap M N f z = pairAct M N B.pos f.1 (pairRes M N h z) := by
  rw [pairMap, dif_pos h]
  rfl

theorem pairMap_mem {A B : (X.prod Y).Site} (f : A ⟶ B) {z : PairTot M N A.pos}
    (hz : z ∈ weightPart M N A) : pairMap M N f z ∈ weightPart M N B := by
  by_cases h : A.pos ≤ B.pos
  · induction hz using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
    | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ c hz
    | mem z hz =>
      obtain ⟨i, j, x, y, hij, rfl⟩ := hz
      rw [pairMap_of_le M N f h, pairRes_tmul]
      refine apply_mem_of_mem_prodPiece ((pairAct M N B.pos).flip _) _
        (fun i' j' hd a ha b hb => ?_) f.2.1
      show pairAct M N B.pos (a ⊗ₜ b) (totRes M h.1 (totOf M A.pos.1 i x) ⊗ₜ
        totRes N h.2 (totOf N A.pos.2 j y)) ∈ weightPart M N B
      rw [pairAct_tmul, TensorProduct.map_tmul]
      have h1 : totRes M h.1 (totOf M A.pos.1 i x) =
          totOf M B.pos.1 i (M.obj.map (homComponent h.1 i i 1) x) := DirectSum.toModule_lof _ _ _
      have h2 : totRes N h.2 (totOf N A.pos.2 j y) =
          totOf N B.pos.2 j (N.obj.map (homComponent h.2 j j 1) y) := DirectSum.toModule_lof _ _ _
      rw [h1, h2, act_totOf rfl ha, act_totOf rfl hb]
      exact Submodule.subset_span ⟨i + i', j + j', _, _, by omega, rfl⟩
  · rw [pairMap, dif_neg h, LinearMap.zero_apply]
    exact zero_mem _

theorem pairMap_id (A : (X.prod Y).Site) (z : PairTot M N A.pos) :
    pairMap M N (𝟙 A) z = z := by
  rw [pairMap_of_le M N _ le_rfl, show (𝟙 A : A ⟶ A).1 = 1 from rfl]
  erw [pairAct_one]
  show pairRes M N (le_refl A.pos) z = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => rw [map_add, hz, hz']
  | tmul x y => rw [pairRes_tmul, totRes_self, totRes_self]

theorem pairMap_zero {A B : (X.prod Y).Site} : pairMap M N (0 : A ⟶ B) = 0 := by
  unfold pairMap
  split_ifs
  · rw [show (0 : A ⟶ B).1 = 0 from rfl]
    erw [map_zero]
    exact LinearMap.zero_comp _
  · rfl

theorem pairMap_comp {A B D : (X.prod Y).Site} (f : A ⟶ B) (g : B ⟶ D)
    (z : PairTot M N A.pos) : pairMap M N (f ≫ g) z = pairMap M N g (pairMap M N f z) := by
  by_cases h₁ : A.pos ≤ B.pos
  · by_cases h₂ : B.pos ≤ D.pos
    · rw [pairMap_of_le M N _ (h₁.trans h₂), pairMap_of_le M N _ h₁, pairMap_of_le M N _ h₂,
        show (f ≫ g).1 = g.1 * (X.prod Y).res h₂ f.1 from
          (Site.compVal_eq f.2.2 _ h₂).trans (mul_comm _ _)]
      erw [pairRes_pairAct, pairAct_mul]
      refine congrArg (fun w => pairAct M N D.pos g.1
        (pairAct M N D.pos ((X.prod Y).res h₂ f.1) w)) ?_
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | tmul x y => simp only [pairRes_tmul, totRes_trans]
    · rw [show g = 0 from Subtype.ext (g.2.2 h₂), Limits.comp_zero, pairMap_zero, pairMap_zero]
      rfl
  · rw [show f = 0 from Subtype.ext (f.2.2 h₁), Limits.zero_comp, pairMap_zero, pairMap_zero]
    exact (map_zero _).symm

/-- The external product of two modules. -/
def obj : (X.prod Y).Modules where
  obj :=
    { obj := fun A => ModuleCat.of ℂ (weightPart M N A)
      map := fun f => ModuleCat.ofHom ((pairMap M N f).restrict fun _ hz => pairMap_mem M N f hz)
      map_id := fun A => ModuleCat.hom_ext <| LinearMap.ext fun z =>
        Subtype.ext (pairMap_id M N A z.1)
      map_comp := fun f g => ModuleCat.hom_ext <| LinearMap.ext fun z =>
        Subtype.ext (pairMap_comp M N f g z.1) }
  property := fun A B r f g => ModuleCat.hom_ext <| LinearMap.ext fun z => Subtype.ext <| by
    show pairMap M N (r • f + g) z.1 = r • pairMap M N f z.1 + pairMap M N g z.1
    unfold pairMap
    split_ifs
    · show pairAct M N B.pos (r • f.1 + g.1) _ = _
      erw [map_add, map_smul]
      rfl
    · simp

variable {M N} {M' : X.Modules} {N' : Y.Modules} (φ : M ⟶ M') (ψ : N ⟶ N')

/-- The map of tensor products of sections. -/
def pairTotMap (U : P × Q) : PairTot M N U →ₗ[ℂ] PairTot M' N' U :=
  TensorProduct.map (totMapLin U.1 φ) (totMapLin U.2 ψ)

theorem pairTotMap_mem (A : (X.prod Y).Site) {z : PairTot M N A.pos}
    (hz : z ∈ weightPart M N A) : pairTotMap φ ψ A.pos z ∈ weightPart M' N' A := by
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
  | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ c hz
  | mem z hz =>
    obtain ⟨i, j, x, y, hij, rfl⟩ := hz
    rw [pairTotMap, TensorProduct.map_tmul, totMapLin_totOf, totMapLin_totOf]
    exact Submodule.subset_span ⟨i, j, _, _, hij, rfl⟩

theorem pairTotMap_pairMap {A B : (X.prod Y).Site} (f : A ⟶ B) (z : PairTot M N A.pos) :
    pairTotMap φ ψ B.pos (pairMap M N f z) = pairMap M' N' f (pairTotMap φ ψ A.pos z) := by
  by_cases h : A.pos ≤ B.pos
  · rw [pairMap_of_le M N f h, pairMap_of_le M' N' f h]
    induction (f.1 : (X.prod Y).ring B.pos) using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' => erw [map_add, map_add]; simp only [LinearMap.add_apply, map_add, hs, hs']
    | tmul a b =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | tmul x y =>
        rw [pairRes_tmul]
        erw [pairAct_tmul, pairAct_tmul]
        rw [pairTotMap, TensorProduct.map_tmul, TensorProduct.map_tmul, pairTotMap,
          TensorProduct.map_tmul, pairRes_tmul, TensorProduct.map_tmul]
        exact congrArg₂ (· ⊗ₜ ·)
          (((totMap B.pos.1 φ).map_smul a _).trans (congrArg (a • ·) (totRes_totMap h.1 φ x)))
          (((totMap B.pos.2 ψ).map_smul b _).trans (congrArg (b • ·) (totRes_totMap h.2 ψ y)))
  · simp [pairMap, h]

/-- The map of external products. -/
def map : obj M N ⟶ obj M' N' :=
  ObjectProperty.homMk
    { app := fun A => ModuleCat.ofHom
        ((pairTotMap φ ψ A.pos).restrict fun _ hz => pairTotMap_mem φ ψ A hz)
      naturality := fun A B f => ModuleCat.hom_ext <| LinearMap.ext fun z =>
        Subtype.ext (pairTotMap_pairMap φ ψ f z.1) }

theorem pairTotMap_totOf (U : P × Q) (i j : ℤ) (x : M.obj.obj (⟨U.1, i⟩ : X.Site))
    (y : N.obj.obj (⟨U.2, j⟩ : Y.Site)) :
    pairTotMap φ ψ U (totOf M U.1 i x ⊗ₜ totOf N U.2 j y) =
      totOf M' U.1 i (φ.hom.app _ x) ⊗ₜ totOf N' U.2 j (ψ.hom.app _ y) := by
  rw [pairTotMap, TensorProduct.map_tmul, totMapLin_totOf, totMapLin_totOf]

/-- Maps of external products agree if they do on tensors of sections. -/
theorem hom_ext {φ₁ φ₂ : obj M N ⟶ obj M' N'}
    (h : ∀ (A : (X.prod Y).Site) (i j : ℤ) (x : M.obj.obj (⟨A.pos.1, i⟩ : X.Site))
      (y : N.obj.obj (⟨A.pos.2, j⟩ : Y.Site)) (hij : i + j = A.wt),
      φ₁.hom.app A ⟨_, Submodule.subset_span ⟨i, j, x, y, hij, rfl⟩⟩ =
        φ₂.hom.app A ⟨_, Submodule.subset_span ⟨i, j, x, y, hij, rfl⟩⟩) : φ₁ = φ₂ := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A => ModuleCat.hom_ext
    (LinearMap.ext fun ⟨z, hz⟩ => ?_)))
  induction hz using Submodule.span_induction with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add z z' hz₀ hz₀' hz hz' =>
    exact (map_add _ (⟨z, hz₀⟩ : weightPart M N A) ⟨z', hz₀'⟩).trans
      ((congrArg₂ (· + ·) hz hz').trans
        (map_add _ (⟨z, hz₀⟩ : weightPart M N A) ⟨z', hz₀'⟩).symm)
  | smul c z hz₀ hz =>
    exact (map_smul _ c (⟨z, hz₀⟩ : weightPart M N A)).trans ((congrArg (c • ·) hz).trans
      (map_smul _ c (⟨z, hz₀⟩ : weightPart M N A)).symm)
  | mem z hz =>
    obtain ⟨i, j, x, y, hij, rfl⟩ := hz
    exact h A i j x y hij

end External

/-- **The external product** `M ⊠ N`: on `U × V` its sections of weight `k` are the sums of the
tensors of a section of `M` on `U` of weight `i` and one of `N` on `V` of weight `j`, for
`i + j = k`, and a product `a ⊗ b` of functions acts by `a ⊗ b`.

See more: standard textbooks
Convention: the torus acts diagonally, so weights add. -/
def externalProduct (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) :
    X.Modules ⥤ Y.Modules ⥤ (X.prod Y).Modules where
  obj M :=
    { obj := External.obj M
      map := fun ψ => External.map (𝟙 M) ψ
      map_id := fun N => External.hom_ext fun A i j x y _ => Subtype.ext <|
        External.pairTotMap_totOf (𝟙 M) (𝟙 N) A.pos i j x y
      map_comp := fun ψ ψ' => External.hom_ext fun A i j x y _ => Subtype.ext <|
        (External.pairTotMap_totOf (𝟙 M) (ψ ≫ ψ') A.pos i j x y).trans
          ((congrArg (External.pairTotMap (𝟙 M) ψ' A.pos)
            (External.pairTotMap_totOf (𝟙 M) ψ A.pos i j x y)).trans
              (External.pairTotMap_totOf (𝟙 M) ψ' A.pos i j _ _)).symm }
  map φ :=
    { app := fun N => External.map φ (𝟙 N)
      naturality := fun N N' ψ => External.hom_ext fun A i j x y _ => Subtype.ext <|
        ((congrArg (External.pairTotMap φ (𝟙 N') A.pos)
            (External.pairTotMap_totOf (𝟙 _) ψ A.pos i j x y)).trans
              (External.pairTotMap_totOf φ (𝟙 N') A.pos i j _ _)).trans
          ((congrArg (External.pairTotMap (𝟙 _) ψ A.pos)
            (External.pairTotMap_totOf φ (𝟙 N) A.pos i j x y)).trans
              (External.pairTotMap_totOf (𝟙 _) ψ A.pos i j _ _)).symm }
  map_id M := NatTrans.ext <| funext fun N => External.hom_ext fun A i j x y _ => Subtype.ext <|
    External.pairTotMap_totOf (𝟙 M) (𝟙 N) A.pos i j x y
  map_comp φ φ' := NatTrans.ext <| funext fun N => External.hom_ext fun A i j x y _ =>
    Subtype.ext <|
      (External.pairTotMap_totOf (φ ≫ φ') (𝟙 N) A.pos i j x y).trans
        ((congrArg (External.pairTotMap φ' (𝟙 N) A.pos)
          (External.pairTotMap_totOf φ (𝟙 N) A.pos i j x y)).trans
            (External.pairTotMap_totOf φ' (𝟙 N) A.pos i j _ _)).symm

end AlgebraicGeometry.GradedRingDiagram

end
