/-
The tensor product of modules over the functions on each open.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SectionPairing

/-!
# The tensor product over the functions on each open

On an open `U` the sections of the tensor product of two modules are the tensor product of their
sections over the functions on `U`, weights adding up, and sections are restricted factor by
factor.  It is the restriction to the diagonal of the external product.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.openwiseTensor`: the tensor product, in both variables.
* `AlgebraicGeometry.GradedRingDiagram.Openwise.sectionsEquiv`: its sections on an open.
* `AlgebraicGeometry.GradedRingDiagram.externalDiagonalIso`: it is the restriction to the diagonal
  of the external product, naturally.
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Linear.RightModule DirectSum
  TensorProduct LaurentCoaction LaurentPolynomial

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} (M N : X.Modules)

namespace Openwise

/-- The tensor product of the sections on an open over the functions there. -/
abbrev OverTot (U : P) : Type := Tot M U ⊗[X.ring U] Tot N U

/-- Restriction, factor by factor. -/
def overRes {U V : P} (h : U ≤ V) : OverTot M N U →ₛₗ[(X.res h).toRingHom] OverTot M N V :=
  TensorProduct.map (totRes M h) (totRes N h)

theorem overRes_tmul {U V : P} (h : U ≤ V) (x : Tot M U) (y : Tot N U) :
    overRes M N h (x ⊗ₜ y) = totRes M h x ⊗ₜ totRes N h y :=
  rfl

theorem overRes_smul {U V : P} (h : U ≤ V) (c : ℂ) (z : OverTot M N U) :
    overRes M N h (c • z) = c • overRes M N h z := by
  rw [← IsScalarTower.algebraMap_smul (X.ring U) c z, LinearMap.map_smulₛₗ]
  show X.res h (algebraMap ℂ _ c) • overRes M N h z = c • overRes M N h z
  rw [AlgHom.commutes, IsScalarTower.algebraMap_smul]

theorem overRes_self (U : P) (z : OverTot M N U) : overRes M N (le_refl U) z = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add z z' hz hz' => rw [map_add, hz, hz']
  | tmul x y => rw [overRes_tmul, totRes_self, totRes_self]

theorem overRes_trans {U V W : P} (h : U ≤ V) (h' : V ≤ W) (z : OverTot M N U) :
    overRes M N h' (overRes M N h z) = overRes M N (h.trans h') z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y => simp only [overRes_tmul, totRes_trans]

/-- The sums of tensors of sections with weights adding up to the weight of `A`. -/
def weightPart (A : X.Site) : Submodule ℂ (OverTot M N A.pos) :=
  Submodule.span ℂ {z | ∃ (i j : ℤ) (x : M.obj.obj (⟨A.pos, i⟩ : X.Site))
    (y : N.obj.obj (⟨A.pos, j⟩ : X.Site)),
    i + j = A.wt ∧ totOf M A.pos i x ⊗ₜ[X.ring A.pos] totOf N A.pos j y = z}

open scoped Classical in
/-- Restriction followed by multiplication with the function of a morphism. -/
def overMap {A B : X.Site} (f : A ⟶ B) : OverTot M N A.pos →ₗ[ℂ] OverTot M N B.pos :=
  if h : A.pos ≤ B.pos then
    { toFun := fun z => f.1 • overRes M N h z
      map_add' := fun z z' => by rw [map_add, smul_add]
      map_smul' := fun c z => by rw [overRes_smul, smul_comm, RingHom.id_apply] }
  else 0

theorem overMap_of_le {A B : X.Site} (f : A ⟶ B) (h : A.pos ≤ B.pos) (z : OverTot M N A.pos) :
    overMap M N f z = f.1 • overRes M N h z := by
  rw [overMap, dif_pos h]
  rfl

variable {M} in
/-- A function of weight `e - w` times the restriction of an element of weight `w`. -/
theorem smul_totRes_totOf_of_mem {U V : P} (h : U ≤ V) {w e : ℤ} {a : X.ring V}
    (ha : a ∈ X.piece V (e - w)) (x : M.obj.obj (⟨U, w⟩ : X.Site)) :
    a • totRes M h (totOf M U w x) = totOf M V e (M.obj.map (Site.homMk h ha) x) :=
  smul_totRes_totOf h (Site.homMk h ha) x

theorem overMap_mem {A B : X.Site} (f : A ⟶ B) {z : OverTot M N A.pos}
    (hz : z ∈ weightPart M N A) : overMap M N f z ∈ weightPart M N B := by
  by_cases h : A.pos ≤ B.pos
  · induction hz using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
    | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ c hz
    | mem z hz =>
      obtain ⟨i, j, x, y, hij, rfl⟩ := hz
      rw [overMap_of_le M N f h, overRes_tmul, TensorProduct.smul_tmul',
        smul_totRes_totOf_of_mem (e := i + (B.wt - A.wt)) h (by
          rw [add_sub_cancel_left]; exact f.2.1), BarOpen.totRes_totOf]
      exact Submodule.subset_span ⟨_, _, _, _, by omega, rfl⟩
  · rw [overMap, dif_neg h, LinearMap.zero_apply]
    exact zero_mem _

theorem overMap_id (A : X.Site) (z : OverTot M N A.pos) : overMap M N (𝟙 A) z = z := by
  rw [overMap_of_le M N _ le_rfl, overRes_self]
  exact one_smul _ z

theorem overMap_zero {A B : X.Site} : overMap M N (0 : A ⟶ B) = 0 := by
  by_cases h : A.pos ≤ B.pos
  · exact LinearMap.ext fun z => (overMap_of_le M N _ h z).trans (zero_smul _ _)
  · exact dif_neg h

theorem overMap_comp {A B D : X.Site} (f : A ⟶ B) (g : B ⟶ D) (z : OverTot M N A.pos) :
    overMap M N (f ≫ g) z = overMap M N g (overMap M N f z) := by
  by_cases h₁ : A.pos ≤ B.pos
  · by_cases h₂ : B.pos ≤ D.pos
    · rw [overMap_of_le M N _ (h₁.trans h₂), overMap_of_le M N _ h₁, overMap_of_le M N _ h₂,
        LinearMap.map_smulₛₗ, overRes_trans, smul_smul,
        show (f ≫ g).1 = X.res h₂ f.1 * g.1 from Site.compVal_eq f.2.2 _ h₂, mul_comm]
      rfl
    · rw [show g = 0 from Subtype.ext (g.2.2 h₂), Limits.comp_zero, overMap_zero, overMap_zero]
      rfl
  · rw [show f = 0 from Subtype.ext (f.2.2 h₁), Limits.zero_comp, overMap_zero, overMap_zero]
    exact (map_zero _).symm

/-- The tensor product of two modules over the functions on each open. -/
def obj : X.Modules where
  obj :=
    { obj := fun A => ModuleCat.of ℂ (weightPart M N A)
      map := fun f => ModuleCat.ofHom ((overMap M N f).restrict fun _ hz => overMap_mem M N f hz)
      map_id := fun A => ModuleCat.hom_ext <| LinearMap.ext fun z =>
        Subtype.ext (overMap_id M N A z.1)
      map_comp := fun f g => ModuleCat.hom_ext <| LinearMap.ext fun z =>
        Subtype.ext (overMap_comp M N f g z.1) }
  property := fun A B r f g => ModuleCat.hom_ext <| LinearMap.ext fun z => Subtype.ext <| by
    show overMap M N (r • f + g) z.1 = r • overMap M N f z.1 + overMap M N g z.1
    by_cases h : A.pos ≤ B.pos
    · rw [overMap_of_le M N _ h, overMap_of_le M N _ h, overMap_of_le M N _ h]
      show (r • f.1 + g.1) • _ = _
      rw [add_smul, smul_assoc]
    · simp [overMap, h]

variable {M N} {M' : X.Modules} {N' : X.Modules} (φ : M ⟶ M') (ψ : N ⟶ N')

/-- The map of tensor products of sections. -/
def overTotMap (U : P) : OverTot M N U →ₗ[X.ring U] OverTot M' N' U :=
  TensorProduct.map (totMap U φ) (totMap U ψ)

theorem overTotMap_totOf (U : P) (i j : ℤ) (x : M.obj.obj (⟨U, i⟩ : X.Site))
    (y : N.obj.obj (⟨U, j⟩ : X.Site)) :
    overTotMap φ ψ U (totOf M U i x ⊗ₜ totOf N U j y) =
      totOf M' U i (φ.hom.app _ x) ⊗ₜ totOf N' U j (ψ.hom.app _ y) :=
  congrArg₂ (· ⊗ₜ[X.ring U] ·) (totMapLin_totOf φ i x) (totMapLin_totOf ψ j y)

theorem overTotMap_mem (A : X.Site) {z : OverTot M N A.pos} (hz : z ∈ weightPart M N A) :
    (overTotMap φ ψ A.pos).restrictScalars ℂ z ∈ weightPart M' N' A := by
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
  | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ c hz
  | mem z hz =>
    obtain ⟨i, j, x, y, hij, rfl⟩ := hz
    exact Submodule.subset_span ⟨i, j, _, _, hij, (overTotMap_totOf φ ψ A.pos i j x y).symm⟩

theorem overTotMap_overMap {A B : X.Site} (f : A ⟶ B) (z : OverTot M N A.pos) :
    overTotMap φ ψ B.pos (overMap M N f z) = overMap M' N' f (overTotMap φ ψ A.pos z) := by
  by_cases h : A.pos ≤ B.pos
  · rw [overMap_of_le M N f h, overMap_of_le M' N' f h, map_smul]
    refine congrArg (f.1 • ·) ?_
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul x y =>
      exact congrArg₂ (· ⊗ₜ[X.ring B.pos] ·) (totRes_totMap h φ x) (totRes_totMap h ψ y)
  · simp [overMap, h]

/-- The map of tensor products. -/
def map : obj M N ⟶ obj M' N' :=
  ObjectProperty.homMk
    { app := fun A => ModuleCat.ofHom
        (((overTotMap φ ψ A.pos).restrictScalars ℂ).restrict fun _ hz => overTotMap_mem φ ψ A hz)
      naturality := fun _ _ f => ModuleCat.hom_ext <| LinearMap.ext fun z =>
        Subtype.ext (overTotMap_overMap φ ψ f z.1) }

theorem map_id : map (𝟙 M) (𝟙 N) = 𝟙 (obj M N) :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun A => ModuleCat.hom_ext <|
    LinearMap.ext fun z => Subtype.ext <| by
      have h (L : X.Modules) : totMap A.pos (𝟙 L) = LinearMap.id :=
        congrArg ModuleCat.Hom.hom ((totFunctor A.pos).map_id L)
      show TensorProduct.map (totMap A.pos (𝟙 M)) (totMap A.pos (𝟙 N)) z.1 = z.1
      rw [h, h, TensorProduct.map_id]
      rfl

theorem map_comp {M'' N'' : X.Modules} (φ' : M' ⟶ M'') (ψ' : N' ⟶ N'') :
    map φ ψ ≫ map φ' ψ' = map (φ ≫ φ') (ψ ≫ ψ') :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun A => ModuleCat.hom_ext <|
    LinearMap.ext fun z => Subtype.ext <| by
      have h {L L' L'' : X.Modules} (f : L ⟶ L') (g : L' ⟶ L'') :
          totMap A.pos (f ≫ g) = totMap A.pos g ∘ₗ totMap A.pos f :=
        congrArg ModuleCat.Hom.hom ((totFunctor A.pos).map_comp f g)
      show TensorProduct.map (totMap A.pos φ') (totMap A.pos ψ')
          (TensorProduct.map (totMap A.pos φ) (totMap A.pos ψ) z.1) =
        TensorProduct.map (totMap A.pos (φ ≫ φ')) (totMap A.pos (ψ ≫ ψ')) z.1
      rw [h, h, TensorProduct.map_comp]
      rfl

end Openwise

/-- **The tensor product over the functions on each open**: on `U` its sections of weight `k` are
the sums of the tensors of a section of `M` of weight `i` and one of `N` of weight `j`, for
`i + j = k`, in the tensor product of their sections over the functions on `U`. -/
def openwiseTensor (X : GradedRingDiagram P) : X.Modules ⥤ X.Modules ⥤ X.Modules where
  obj M :=
    { obj := Openwise.obj M
      map := fun ψ => Openwise.map (𝟙 M) ψ
      map_id := fun _ => Openwise.map_id
      map_comp := fun ψ ψ' => by rw [Openwise.map_comp, Category.comp_id] }
  map φ :=
    { app := fun N => Openwise.map φ (𝟙 N)
      naturality := fun N N' ψ => by
        simp only [Openwise.map_comp, Category.comp_id, Category.id_comp] }
  map_id M := NatTrans.ext <| funext fun _ => Openwise.map_id
  map_comp φ φ' := NatTrans.ext <| funext fun N => by
    show Openwise.map (φ ≫ φ') (𝟙 N) = Openwise.map φ (𝟙 N) ≫ Openwise.map φ' (𝟙 N)
    rw [Openwise.map_comp, Category.comp_id]

/-! ### Sections -/

namespace Openwise

variable {M N} {U : P}

theorem totOf_mk_eq {k k' : ℤ} (hk : k = k') {z z' : OverTot M N U} (hz : z = z')
    (h : z ∈ weightPart M N (⟨U, k⟩ : X.Site)) (h' : z' ∈ weightPart M N (⟨U, k'⟩ : X.Site)) :
    totOf (obj M N) U k ⟨z, h⟩ = totOf (obj M N) U k' ⟨z', h'⟩ := by
  subst hk hz
  rfl

theorem tmul_mem (i j : ℤ) (x : M.obj.obj (⟨U, i⟩ : X.Site)) (y : N.obj.obj (⟨U, j⟩ : X.Site)) :
    totOf M U i x ⊗ₜ[X.ring U] totOf N U j y ∈ weightPart M N (⟨U, i + j⟩ : X.Site) :=
  Submodule.subset_span ⟨i, j, x, y, rfl, rfl⟩

variable (M N U) in
/-- The tensor of two sections of given weights. -/
def tmulOf (i j : ℤ) : M.obj.obj (⟨U, i⟩ : X.Site) →ₗ[ℂ] N.obj.obj (⟨U, j⟩ : X.Site) →ₗ[ℂ]
    Tot (obj M N) U :=
  LinearMap.mk₂ ℂ (fun x y => totOf (obj M N) U (i + j) ⟨_, tmul_mem i j x y⟩)
    (fun x x' y => (congrArg (totOf (obj M N) U (i + j)) (Subtype.ext
      ((congrArg (· ⊗ₜ[X.ring U] totOf N U j y) (map_add (totOf M U i) x x')).trans
        (TensorProduct.add_tmul _ _ _)))).trans (map_add _ _ _))
    (fun c x y => (congrArg (totOf (obj M N) U (i + j)) (Subtype.ext
      (congrArg (· ⊗ₜ[X.ring U] totOf N U j y) (map_smul (totOf M U i) c x)))).trans
        (map_smul _ c _))
    (fun x y y' => (congrArg (totOf (obj M N) U (i + j)) (Subtype.ext
      ((congrArg (totOf M U i x ⊗ₜ[X.ring U] ·) (map_add (totOf N U j) y y')).trans
        (TensorProduct.tmul_add _ _ _)))).trans (map_add _ _ _))
    fun c x y => (congrArg (totOf (obj M N) U (i + j)) (Subtype.ext
      ((congrArg (totOf M U i x ⊗ₜ[X.ring U] ·) (map_smul (totOf N U j) c y)).trans
        (TensorProduct.tmul_smul c _ _)))).trans (map_smul _ c _)

open scoped Classical in
variable (M N U) in
/-- The tensor of two sections. -/
def tmulLin : Tot M U →ₗ[ℂ] Tot N U →ₗ[ℂ] Tot (obj M N) U :=
  DirectSum.toModule ℂ ℤ _ fun i =>
    (DirectSum.toModule ℂ ℤ (M.obj.obj (⟨U, i⟩ : X.Site) →ₗ[ℂ] Tot (obj M N) U) fun j =>
      (tmulOf M N U i j).flip).flip

theorem tmulLin_totOf (i j : ℤ) (x : M.obj.obj (⟨U, i⟩ : X.Site))
    (y : N.obj.obj (⟨U, j⟩ : X.Site)) :
    tmulLin M N U (totOf M U i x) (totOf N U j y) =
      totOf (obj M N) U (i + j) ⟨_, tmul_mem i j x y⟩ := by
  rw [tmulLin, DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof]
  rfl

/-- Induction on tensors of sections of given weights. -/
theorem over_induction {motive : OverTot M N U → Prop}
    (htmul : ∀ i j (x : M.obj.obj (⟨U, i⟩ : X.Site)) (y : N.obj.obj (⟨U, j⟩ : X.Site)),
      motive (totOf M U i x ⊗ₜ totOf N U j y))
    (hadd : ∀ z z', motive z → motive z' → motive (z + z')) (z : OverTot M N U) : motive z := by
  have h0 : motive 0 := by simpa using htmul 0 0 0 0
  induction z using TensorProduct.induction_on with
  | zero => exact h0
  | add z z' hz hz' => exact hadd z z' hz hz'
  | tmul x y =>
    induction x using DirectSum.induction_on with
    | zero => rw [TensorProduct.zero_tmul]; exact h0
    | add x x' hx hx' => rw [TensorProduct.add_tmul]; exact hadd _ _ hx hx'
    | of i x =>
      induction y using DirectSum.induction_on with
      | zero => rw [TensorProduct.tmul_zero]; exact h0
      | add y y' hy hy' => rw [TensorProduct.tmul_add]; exact hadd _ _ hy hy'
      | of j y => exact htmul i j x y

theorem obj_map_mk {A B : X.Site} (f : A ⟶ B) {z : OverTot M N A.pos}
    (hz : z ∈ weightPart M N A) :
    (obj M N).obj.map f (⟨z, hz⟩ : weightPart M N A) =
      (⟨overMap M N f z, overMap_mem M N f hz⟩ : weightPart M N B) :=
  rfl

/-- A function of weight `d` times an element of weight `k`. -/
theorem smul_totOf_mk {k d e : ℤ} (he : k + d = e) {r : X.ring U} (hr : r ∈ X.piece U d)
    {z : OverTot M N U} (hz : z ∈ weightPart M N (⟨U, k⟩ : X.Site))
    (h : r • z ∈ weightPart M N (⟨U, e⟩ : X.Site)) :
    r • totOf (obj M N) U k ⟨z, hz⟩ = totOf (obj M N) U e ⟨r • z, h⟩ := by
  have h₁ := smul_totOf (M := obj M N) he hr (⟨z, hz⟩ : weightPart M N (⟨U, k⟩ : X.Site))
  rw [obj_map_mk] at h₁
  refine h₁.trans (totOf_mk_eq rfl ?_ _ _)
  refine (overMap_of_le M N (A := (⟨U, k⟩ : X.Site)) (B := ⟨U, e⟩) _ le_rfl z).trans ?_
  show r • overRes M N (le_refl U) z = r • z
  rw [overRes_self]

/-- The tensor is bilinear over the functions. -/
theorem tmulLin_smul (r : X.ring U) (x : Tot M U) (y : Tot N U) :
    tmulLin M N U (r • x) y = r • tmulLin M N U x y ∧
      tmulLin M N U x (r • y) = r • tmulLin M N U x y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' =>
    simp only [smul_add, map_add, LinearMap.add_apply, hx.1, hx'.1, hx.2, hx'.2, and_self]
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [smul_add, map_add, hy.1, hy'.1, hy.2, hy'.2, and_self]
    | of j y =>
      induction r using piece_induction with
      | hadd a b ha hb =>
        simp only [add_smul, map_add, LinearMap.add_apply, ha.1, hb.1, ha.2, hb.2, and_self]
      | hpiece d r hr =>
        have h₁ : r • (totOf M U i x ⊗ₜ[X.ring U] totOf N U j y) = _ :=
          congrArg (· ⊗ₜ[X.ring U] totOf N U j y) (smul_totOf rfl hr x)
        have h₂ : r • (totOf M U i x ⊗ₜ[X.ring U] totOf N U j y) = _ :=
          (TensorProduct.tmul_smul r _ _).symm.trans
            (congrArg (totOf M U i x ⊗ₜ[X.ring U] ·) (smul_totOf rfl hr y))
        have h := smul_totOf_mk (e := i + j + d) rfl hr (tmul_mem i j x y) (by
          rw [h₂, add_assoc]; exact tmul_mem _ _ _ _)
        constructor
        · show tmulLin M N U (r • totOf M U i x) (totOf N U j y) =
            r • tmulLin M N U (totOf M U i x) (totOf N U j y)
          rw [smul_totOf rfl hr, tmulLin_totOf, tmulLin_totOf, h]
          exact totOf_mk_eq (by ring) h₁.symm _ _
        · show tmulLin M N U (totOf M U i x) (r • totOf N U j y) =
            r • tmulLin M N U (totOf M U i x) (totOf N U j y)
          rw [smul_totOf rfl hr, tmulLin_totOf, tmulLin_totOf, h]
          exact totOf_mk_eq (by ring) h₂.symm _ _

/-- Restriction of an element of weight `k`. -/
theorem totRes_totOf_mk {V : P} (h : U ≤ V) {k : ℤ} {z : OverTot M N U}
    (hz : z ∈ weightPart M N (⟨U, k⟩ : X.Site))
    (hz' : overRes M N h z ∈ weightPart M N (⟨V, k⟩ : X.Site)) :
    totRes (obj M N) h (totOf (obj M N) U k ⟨z, hz⟩) = totOf (obj M N) V k ⟨_, hz'⟩ := by
  have h₁ := BarOpen.totRes_totOf (obj M N) h k (⟨z, hz⟩ : weightPart M N (⟨U, k⟩ : X.Site))
  rw [obj_map_mk] at h₁
  refine h₁.trans (totOf_mk_eq rfl ?_ _ _)
  refine (overMap_of_le M N (A := (⟨U, k⟩ : X.Site)) (B := ⟨V, k⟩) _ h z).trans ?_
  rw [homComponent_coe h (by rw [sub_self]; exact one_mem_piece V)]
  exact one_smul (X.ring V) _

variable (M N) in
/-- **Sections pair to their tensor.** -/
def sectionPairing : SectionPairing M N (obj M N) where
  bilin U := LinearMap.mk₂ (X.ring U) (fun x y => tmulLin M N U x y)
    (fun x x' y => by rw [map_add, LinearMap.add_apply]) (fun r x y => (tmulLin_smul r x y).1)
    (fun x y y' => map_add _ y y') fun r x y => (tmulLin_smul r x y).2
  res {U V} h x y := by
    show totRes (obj M N) h (tmulLin M N U x y) = tmulLin M N V (totRes M h x) (totRes N h y)
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | of i x =>
      induction y using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | add y y' hy hy' => simp only [map_add, hy, hy']
      | of j y =>
        show totRes (obj M N) h (tmulLin M N U (totOf M U i x) (totOf N U j y)) =
          tmulLin M N V (totRes M h (totOf M U i x)) (totRes N h (totOf N U j y))
        have e : overRes M N h (totOf M U i x ⊗ₜ totOf N U j y) = _ :=
          congrArg₂ (· ⊗ₜ[X.ring V] ·) (BarOpen.totRes_totOf M h i x) (BarOpen.totRes_totOf N h j y)
        rw [tmulLin_totOf, totRes_totOf_mk h _ (by rw [e]; exact tmul_mem _ _ _ _),
          BarOpen.totRes_totOf, BarOpen.totRes_totOf, tmulLin_totOf]
        exact totOf_mk_eq rfl e _ _
  weight U i j x y := ⟨_, tmulLin_totOf i j x y⟩

theorem bijective_lift_sectionPairing (U : P) :
    Function.Bijective (TensorProduct.lift ((sectionPairing M N).bilin U)) := by
  let f : Tot (obj M N) U →ₗ[ℂ] OverTot M N U :=
    DirectSum.toModule ℂ ℤ _ fun k => (weightPart M N (⟨U, k⟩ : X.Site)).subtype
  let g := TensorProduct.lift ((sectionPairing M N).bilin U)
  have hf (k : ℤ) (z : weightPart M N (⟨U, k⟩ : X.Site)) : f (totOf (obj M N) U k z) = z.1 :=
    DirectSum.toModule_lof _ _ _
  have hg (k : ℤ) (z : OverTot M N U) (hz : z ∈ weightPart M N (⟨U, k⟩ : X.Site)) :
      g z = totOf (obj M N) U k ⟨z, hz⟩ := by
    induction hz using Submodule.span_induction with
    | zero => exact (map_zero g).trans (map_zero _).symm
    | add z z' h h' hz hz' =>
      exact (map_add g z z').trans ((congrArg₂ (· + ·) hz hz').trans (map_add _ _ _).symm)
    | smul c z h hz =>
      exact (g.map_smul_of_tower c z).trans ((congrArg (c • ·) hz).trans (map_smul _ c _).symm)
    | mem z hz =>
      obtain ⟨i, j, x, y, hij, rfl⟩ := hz
      exact (tmulLin_totOf i j x y).trans (totOf_mk_eq hij rfl _ _)
  refine Function.bijective_iff_has_inverse.2 ⟨f, fun z => ?_, fun w => ?_⟩
  · induction z using over_induction with
    | htmul i j x y => exact (congrArg f (tmulLin_totOf i j x y)).trans (hf _ _)
    | hadd z z' hz hz' => rw [map_add, map_add, hz, hz']
  · induction w using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | add w w' hw hw' => rw [map_add, map_add, hw, hw']
    | of k z => exact (congrArg g (hf k z)).trans (hg k z.1 z.2)

variable (M N) in
/-- **The sections on an open are the tensor product of the sections** over the functions there. -/
def sectionsEquiv (U : P) : Tot M U ⊗[X.ring U] Tot N U ≃ₗ[X.ring U] Tot (obj M N) U :=
  LinearEquiv.ofBijective _ (bijective_lift_sectionPairing U)

theorem tmulLin_totMap {M' N' : X.Modules} (φ : M ⟶ M') (ψ : N ⟶ N') (x : Tot M U) (y : Tot N U) :
    tmulLin M' N' U (totMap U φ x) (totMap U ψ y) = totMap U (map φ ψ) (tmulLin M N U x y) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | of j y =>
      show tmulLin M' N' U (totMapLin U φ (totOf M U i x)) (totMapLin U ψ (totOf N U j y)) =
        totMapLin U (map φ ψ) (tmulLin M N U (totOf M U i x) (totOf N U j y))
      rw [totMapLin_totOf, totMapLin_totOf, tmulLin_totOf, tmulLin_totOf]
      refine Eq.trans ?_ (totMapLin_totOf (map φ ψ) (i + j)
        (⟨_, tmul_mem i j x y⟩ : weightPart M N (⟨U, i + j⟩ : X.Site))).symm
      exact totOf_mk_eq rfl (overTotMap_totOf φ ψ U i j x y).symm _ _

end Openwise

open Openwise in
/-- **The tensor product is the restriction to the diagonal of the external product.** -/
def externalDiagonalIso (X : GradedRingDiagram P) :
    externalProduct X X ⋙ (Functor.whiskeringRight _ _ _).obj
      (tensorWith (Map.diagonal X).bimodule) ≅ openwiseTensor X :=
  NatIso.ofComponents
    (fun M => NatIso.ofComponents
      (fun N => @asIso _ _ _ _ (sectionPairing M N).toPairing.descTensor
        ((sectionPairing M N).isIso_descTensor bijective_lift_sectionPairing))
      fun {N N'} ψ => (sectionPairing M N).map₂_comp_descTensor (sectionPairing M N')
        (((openwiseTensor X).obj M).map ψ) (fun _ x y => tmulLin_totMap (𝟙 M) ψ x y) rfl)
    fun {M M'} φ => NatTrans.ext <| funext fun N => (sectionPairing M N).map₂_comp_descTensor
      (sectionPairing M' N) (((openwiseTensor X).map φ).app N)
        (fun _ x y => tmulLin_totMap φ (𝟙 N) x y) rfl

end AlgebraicGeometry.GradedRingDiagram

end
