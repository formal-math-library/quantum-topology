import Canon.Lemmas.Algebra.SimplicialModules.GradedSum
import Canon.Lemmas.Algebra.SimplicialModules.Contraction

/-!
# Cotensors of simplicial modules with standard simplices

The cotensor of a simplicial module `M` with `Δ[p]` has at the level `q` the natural families of
elements of `M` at pairs of simplices of `Δ[p]` and `Δ[q]`.  It contracts onto `M` by putting
the first values of a simplex of `Δ[p]` to zero, so the constants `M → M ^ Δ[p]` and evaluation at
every vertex are total quasi-isomorphisms of complexes.

## Main definitions and results

* `SimplicialDifferential.cotensor p`, with `constants p`, `vertexEval v`, `cotensorFlip`.
* `SimplicialDifferential.totalQuasiIsos_constants`, `totalQuasiIsos_vertexEval`.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}

section Objects

variable (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) (p : SimplexCategory)

/-- Families of elements at pairs of simplices, over the ring of the second target. -/
@[reducible] def PairFamilies (q : SimplexCategoryᵒᵖ) : Type u :=
  ∀ (m : SimplexCategory) (_ : m ⟶ p) (β : m ⟶ q.unop),
    (ModuleCat.restrictScalars ((A ⋙ forget₂ CommRingCat RingCat).map β.op).hom).obj (M.obj (op m))

/-- The natural families. -/
noncomputable def naturalFamilies (q : SimplexCategoryᵒᵖ) :
    Submodule ((A ⋙ forget₂ CommRingCat RingCat).obj q) (PairFamilies M p q) where
  carrier := {φ | ∀ (m m' : SimplexCategory) (θ : m' ⟶ m) (α : m ⟶ p) (β : m ⟶ q.unop),
    M.map θ.op (φ m α β) = φ m' (θ ≫ α) (θ ≫ β)}
  add_mem' {φ ψ} hφ hψ m m' θ α β :=
    (map_add (M.presheaf.map θ.op).hom _ _).trans (congrArg₂ (· + ·) (hφ m m' θ α β) (hψ m m' θ α β))
  zero_mem' m m' θ α β := map_zero (M.presheaf.map θ.op).hom
  smul_mem' r φ hφ m m' θ α β := by
    refine (M.map_smul θ.op ((A ⋙ forget₂ CommRingCat RingCat).map β.op r) (φ m α β)).trans ?_
    refine congrArg₂ (fun (s : (A ⋙ forget₂ CommRingCat RingCat).obj (op m'))
      (x : M.obj (op m')) => s • x) ?_ (hφ m m' θ α β)
    exact (ConcreteCategory.congr_hom
      ((A ⋙ forget₂ CommRingCat RingCat).map_comp β.op θ.op) r).symm

/-- The values of a family. -/
def familyValue {q : SimplexCategoryᵒᵖ} (φ : naturalFamilies M p q) {m : SimplexCategory}
    (α : m ⟶ p) (β : m ⟶ q.unop) : M.obj (op m) :=
  φ.1 m α β

/-- Families with the same values are equal. -/
theorem family_ext {q : SimplexCategoryᵒᵖ} {φ ψ : naturalFamilies M p q}
    (h : ∀ (m : SimplexCategory) (α : m ⟶ p) (β : m ⟶ q.unop),
      familyValue M p φ α β = familyValue M p ψ α β) : φ = ψ :=
  Subtype.ext (funext fun m => funext fun α => funext fun β => h m α β)

/-- The values of a family are natural. -/
theorem familyValue_natural {q : SimplexCategoryᵒᵖ} (φ : naturalFamilies M p q)
    {m m' : SimplexCategory} (θ : m' ⟶ m) (α : m ⟶ p) (β : m ⟶ q.unop) :
    M.map θ.op (familyValue M p φ α β) = familyValue M p φ (θ ≫ α) (θ ≫ β) :=
  φ.2 m m' θ α β

/-- The simplicial abelian group of natural families. -/
noncomputable def familyGroup : SimplexCategoryᵒᵖ ⥤ Ab.{u} where
  obj q := AddCommGrpCat.of (naturalFamilies M p q)
  map {q q'} η := AddCommGrpCat.ofHom
    { toFun := fun φ => ⟨fun m α β => familyValue M p φ α (β ≫ η.unop), fun m m' θ α β => by
        refine (familyValue_natural M p φ θ α (β ≫ η.unop)).trans ?_
        exact congrArg (familyValue M p φ (θ ≫ α)) (Category.assoc θ β η.unop).symm⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id q := AddCommGrpCat.ext fun φ => family_ext M p fun m α β =>
    congrArg (familyValue M p φ α) (Category.comp_id β)
  map_comp {q q' q''} η η' := AddCommGrpCat.ext fun φ => family_ext M p fun m α β =>
    congrArg (familyValue M p φ α) (Category.assoc β η'.unop η.unop).symm

noncomputable instance (q : SimplexCategoryᵒᵖ) :
    Module ((A ⋙ forget₂ CommRingCat RingCat).obj q) ((familyGroup M p).obj q) :=
  inferInstanceAs (Module ((A ⋙ forget₂ CommRingCat RingCat).obj q) (naturalFamilies M p q))

/-- The cotensor of a simplicial module with a standard simplex. -/
noncomputable def cotensorObj : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat) :=
  PresheafOfModules.ofPresheaf (familyGroup M p) fun q q' η r φ => family_ext M p fun m α β =>
    congrArg (fun s : (A ⋙ forget₂ CommRingCat RingCat).obj (op m) =>
        s • familyValue M p φ α (β ≫ η.unop))
      (ConcreteCategory.congr_hom ((A ⋙ forget₂ CommRingCat RingCat).map_comp η β.op) r)

/-- The values of an element of the cotensor. -/
noncomputable def valueAt {q : SimplexCategoryᵒᵖ} (φ : (cotensorObj M p).obj q)
    {m : SimplexCategory} (α : m ⟶ p) (β : m ⟶ q.unop) : M.obj (op m) :=
  familyValue M p φ α β

/-- Elements of the cotensor with the same values are equal. -/
theorem cotensor_ext {q : SimplexCategoryᵒᵖ} {φ ψ : (cotensorObj M p).obj q}
    (h : ∀ (m : SimplexCategory) (α : m ⟶ p) (β : m ⟶ q.unop),
      valueAt M p φ α β = valueAt M p ψ α β) : φ = ψ :=
  family_ext M p h

/-- The values of a moved element. -/
theorem valueAt_map {q q' : SimplexCategoryᵒᵖ} (η : q ⟶ q') (φ : (cotensorObj M p).obj q)
    {m : SimplexCategory} (α : m ⟶ p) (β : m ⟶ q'.unop) :
    valueAt M p ((cotensorObj M p).map η φ) α β = valueAt M p φ α (β ≫ η.unop) :=
  rfl

/-- The values are natural. -/
theorem valueAt_natural {q : SimplexCategoryᵒᵖ} (φ : (cotensorObj M p).obj q)
    {m m' : SimplexCategory} (θ : m' ⟶ m) (α : m ⟶ p) (β : m ⟶ q.unop) :
    M.map θ.op (valueAt M p φ α β) = valueAt M p φ (θ ≫ α) (θ ≫ β) :=
  familyValue_natural M p φ θ α β

/-- The constant families. -/
noncomputable def constantsApp : M ⟶ cotensorObj M p :=
  PresheafOfModules.homMk
    { app := fun q => AddCommGrpCat.ofHom
        { toFun := fun x => (⟨fun m _ β => M.map β.op x, fun m m' θ α β =>
            (ConcreteCategory.congr_hom (M.presheaf.map_comp β.op θ.op) x).symm⟩ :
              naturalFamilies M p q)
          map_zero' := family_ext M p fun m _ β => map_zero (M.presheaf.map β.op).hom
          map_add' := fun x y => family_ext M p fun m _ β => map_add (M.presheaf.map β.op).hom x y }
      naturality := fun q q' η => AddCommGrpCat.ext fun x => family_ext M p fun m _ β =>
        (ConcreteCategory.congr_hom (M.presheaf.map_comp η β.op) x).symm }
    fun q r x => family_ext M p fun m _ β => M.map_smul β.op r x

/-- The values of a constant family. -/
theorem valueAt_constantsApp {q : SimplexCategoryᵒᵖ} (x : M.obj q) {m : SimplexCategory}
    (α : m ⟶ p) (β : m ⟶ q.unop) :
    valueAt M p ((constantsApp M p).app q x) α β = M.map β.op x :=
  rfl

end Objects

variable {M N : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}

/-- The cotensor of a map. -/
noncomputable def cotensorMap (g : M ⟶ N) (p : SimplexCategory) :
    cotensorObj M p ⟶ cotensorObj N p :=
  PresheafOfModules.homMk
    { app := fun q => AddCommGrpCat.ofHom
        { toFun := fun φ => (⟨fun m α β => g.app (op m) (valueAt M p φ α β),
            fun m m' θ α β => (PresheafOfModules.naturality_apply g θ.op _).symm.trans
              (congrArg (g.app (op m')) (valueAt_natural M p φ θ α β))⟩ : naturalFamilies N p q)
          map_zero' := family_ext N p fun m _ _ => map_zero (g.app (op m)).hom
          map_add' := fun φ ψ => family_ext N p fun m α β =>
            map_add (g.app (op m)).hom (valueAt M p φ α β) (valueAt M p ψ α β) }
      naturality := fun q q' η => rfl }
    fun q r φ => family_ext N p fun m α β => (g.app (op m)).hom.map_smul _ _

/-- The values of the cotensor of a map. -/
theorem valueAt_cotensorMap (g : M ⟶ N) (p : SimplexCategory) {q : SimplexCategoryᵒᵖ}
    (φ : (cotensorObj M p).obj q) {m : SimplexCategory} (α : m ⟶ p) (β : m ⟶ q.unop) :
    valueAt N p ((cotensorMap g p).app q φ) α β = g.app (op m) (valueAt M p φ α β) :=
  rfl

/-- Cotensor with a standard simplex, as a functor. -/
noncomputable def cotensor (p : SimplexCategory) :
    PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat) ⥤
      PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat) where
  obj M := cotensorObj M p
  map g := cotensorMap g p
  map_id M := PresheafOfModules.hom_ext fun q => ModuleCat.hom_ext (LinearMap.ext fun φ =>
    cotensor_ext M p fun _ _ _ => rfl)
  map_comp g h := PresheafOfModules.hom_ext fun q => ModuleCat.hom_ext (LinearMap.ext fun φ =>
    cotensor_ext _ p fun _ _ _ => rfl)

noncomputable instance (p : SimplexCategory) : (cotensor (A := A) p).Additive where
  map_add {M N} {g h} := PresheafOfModules.hom_ext fun q => ModuleCat.hom_ext (LinearMap.ext
    fun φ => cotensor_ext N p fun _ _ _ => rfl)

/-- Precomposition on the standard simplices. -/
noncomputable def cotensorPre {p p' : SimplexCategory} (θ : p' ⟶ p) :
    cotensor (A := A) p ⟶ cotensor p' where
  app M := PresheafOfModules.homMk
    { app := fun q => AddCommGrpCat.ofHom
        { toFun := fun φ => (⟨fun m α β => valueAt M p φ (α ≫ θ) β, fun m m' η α β =>
            (valueAt_natural M p φ η (α ≫ θ) β).trans (congrArg (fun γ => valueAt M p φ γ (η ≫ β))
              (Category.assoc η α θ).symm)⟩ : naturalFamilies M p' q)
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      naturality := fun q q' η => rfl }
    fun q r φ => rfl
  naturality M N g := PresheafOfModules.hom_ext fun q => ModuleCat.hom_ext (LinearMap.ext
    fun φ => rfl)

/-- The values of a precomposed element. -/
theorem valueAt_cotensorPre {p p' : SimplexCategory} (θ : p' ⟶ p) {q : SimplexCategoryᵒᵖ}
    (φ : (cotensorObj M p).obj q) {m : SimplexCategory} (α : m ⟶ p') (β : m ⟶ q.unop) :
    valueAt M p' (((cotensorPre θ).app M).app q φ) α β = valueAt M p φ (α ≫ θ) β :=
  rfl

theorem cotensorPre_id (p : SimplexCategory) : cotensorPre (A := A) (𝟙 p) = 𝟙 _ :=
  NatTrans.ext (funext fun M => PresheafOfModules.hom_ext fun q => ModuleCat.hom_ext
    (LinearMap.ext fun φ => cotensor_ext M p fun m α β =>
      congrArg (fun γ => valueAt M p φ γ β) (Category.comp_id α)))

theorem cotensorPre_comp {p p' p'' : SimplexCategory} (θ : p' ⟶ p) (θ' : p'' ⟶ p') :
    cotensorPre (A := A) (θ' ≫ θ) = cotensorPre θ ≫ cotensorPre θ' :=
  NatTrans.ext (funext fun M => PresheafOfModules.hom_ext fun q => ModuleCat.hom_ext
    (LinearMap.ext fun φ => cotensor_ext M p'' fun m α β =>
      congrArg (fun γ => valueAt M p φ γ β) (Category.assoc α θ' θ).symm))

/-- The constant families, natural in the module. -/
noncomputable def constants (p : SimplexCategory) :
    𝟭 (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) ⟶ cotensor p where
  app M := constantsApp M p
  naturality M N g := PresheafOfModules.hom_ext fun q => ModuleCat.hom_ext (LinearMap.ext
    fun x => cotensor_ext N p fun m α β => (PresheafOfModules.naturality_apply g β.op x).symm)

theorem constants_comp_cotensorPre {p p' : SimplexCategory} (θ : p' ⟶ p) :
    constants (A := A) p ≫ cotensorPre θ = constants p' :=
  rfl

/-- The map to a simplex of its constant value at a vertex. -/
abbrev toVertex (m : SimplexCategory) {p : SimplexCategory} (v : ⦋0⦌ ⟶ p) : m ⟶ p :=
  SimplexCategory.const m ⦋0⦌ 0 ≫ v

theorem comp_toVertex {m m' p : SimplexCategory} (θ : m' ⟶ m) (v : ⦋0⦌ ⟶ p) :
    θ ≫ toVertex m v = toVertex m' v :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) (Subsingleton.elim _ _))

/-- Evaluation at a vertex of the standard simplex. -/
noncomputable def vertexEval {p : SimplexCategory} (v : ⦋0⦌ ⟶ p) :
    cotensor (A := A) p ⟶ 𝟭 _ where
  app M := PresheafOfModules.homMk
    { app := fun q => AddCommGrpCat.ofHom
        ({ toFun := fun φ => valueAt M p φ (toVertex q.unop v) (𝟙 q.unop)
           map_zero' := rfl
           map_add' := fun _ _ => rfl } : (cotensorObj M p).obj q →+ M.obj q)
      naturality := fun q q' η => AddCommGrpCat.ext fun φ => by
        refine ((valueAt_natural M p φ η.unop (toVertex q.unop v) (𝟙 q.unop)).trans ?_).symm
        exact congrArg₂ (valueAt M p φ) (comp_toVertex η.unop v)
          ((Category.comp_id _).trans (Category.id_comp _).symm) }
    fun q r φ => congrArg (fun s : (A ⋙ forget₂ CommRingCat RingCat).obj q =>
        s • valueAt M p φ (toVertex q.unop v) (𝟙 q.unop))
      (ConcreteCategory.congr_hom ((A ⋙ forget₂ CommRingCat RingCat).map_id q) r)
  naturality M N g := PresheafOfModules.hom_ext fun q => ModuleCat.hom_ext (LinearMap.ext
    fun φ => rfl)

theorem constants_comp_vertexEval {p : SimplexCategory} (v : ⦋0⦌ ⟶ p) :
    constants (A := A) p ≫ vertexEval v = 𝟙 _ :=
  NatTrans.ext (funext fun M => PresheafOfModules.hom_ext fun q => ModuleCat.hom_ext
    (LinearMap.ext fun x => show M.map (𝟙 q.unop).op x = x from
      (ConcreteCategory.congr_hom (M.presheaf.map_id q) x :)))

/-- Exchange of the two simplices of the pairs. -/
noncomputable def cotensorFlip (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))
    (p q : SimplexCategory) : (cotensorObj M p).obj (op q) ≃+ (cotensorObj M q).obj (op p) where
  toFun φ := (⟨fun m α β => valueAt M p φ β α, fun _ _ θ α β => valueAt_natural M p φ θ β α⟩ :
    naturalFamilies M q (op p))
  invFun φ := (⟨fun m α β => valueAt M q φ β α, fun _ _ θ α β => valueAt_natural M q φ θ β α⟩ :
    naturalFamilies M p (op q))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The values of an exchanged element. -/
theorem valueAt_cotensorFlip (p q : SimplexCategory) (φ : (cotensorObj M p).obj (op q))
    {m : SimplexCategory} (α : m ⟶ q) (β : m ⟶ p) :
    valueAt M q (cotensorFlip M p q φ) α β = valueAt M p φ β α :=
  rfl

section Contraction

variable (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) {p : SimplexCategory}

/-- A simplex with its values put to zero where another one is below `k`. -/
def collapseBelow (k : ℕ) {m q : SimplexCategory} (α : m ⟶ p) (β : m ⟶ q) : m ⟶ p :=
  SimplexCategory.Hom.mk
    ⟨fun j => if (β.toOrderHom j : ℕ) < k then 0 else α.toOrderHom j, fun i j hij => by
      dsimp only
      split_ifs with hi hj hj
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (lt_of_le_of_lt (Fin.val_fin_le.2 (β.toOrderHom.monotone hij)) hj) hi
      · exact α.toOrderHom.monotone hij⟩

theorem comp_collapseBelow (k : ℕ) {m m' q : SimplexCategory} (θ : m' ⟶ m) (α : m ⟶ p)
    (β : m ⟶ q) : θ ≫ collapseBelow k α β = collapseBelow k (θ ≫ α) (θ ≫ β) := by
  ext j : 3
  rfl

theorem collapseBelow_zero {m q : SimplexCategory} (α : m ⟶ p) (β : m ⟶ q) :
    collapseBelow 0 α β = α := by
  ext j : 3
  change (if (β.toOrderHom j : ℕ) < 0 then 0 else α.toOrderHom j) = α.toOrderHom j
  simp

theorem collapseBelow_of_le {k : ℕ} {m q : SimplexCategory} (hk : q.len + 1 ≤ k) (α : m ⟶ p)
    (β : m ⟶ q) : collapseBelow k α β = toVertex m (SimplexCategory.const ⦋0⦌ p 0) := by
  ext j : 3
  change (if (β.toOrderHom j : ℕ) < k then 0 else α.toOrderHom j) = 0
  rw [if_pos ((β.toOrderHom j).isLt.trans_le hk)]

theorem collapseBelow_comp {k k' : ℕ} {m q q' : SimplexCategory} (θ : q ⟶ q')
    (h : ∀ j, (θ.toOrderHom j : ℕ) < k ↔ (j : ℕ) < k') (α : m ⟶ p) (β : m ⟶ q) :
    collapseBelow k α (β ≫ θ) = collapseBelow k' α β := by
  ext j : 3
  change (if (θ.toOrderHom (β.toOrderHom j) : ℕ) < k then 0 else α.toOrderHom j) =
    if (β.toOrderHom j : ℕ) < k' then 0 else α.toOrderHom j
  simp only [h]

/-- The homotopy operators of the contraction. -/
noncomputable def contractAt {n : ℕ} (i : Fin (n + 1)) :
    (cotensorObj M p).obj (op ⦋n⦌) →+ (cotensorObj M p).obj (op ⦋n + 1⦌) where
  toFun φ := (⟨fun m α β => valueAt M p φ (collapseBelow ((i : ℕ) + 1) α β)
      (β ≫ SimplexCategory.σ i), fun m m' θ α β =>
        (valueAt_natural M p φ θ _ _).trans (congrArg₂ (valueAt M p φ)
          (comp_collapseBelow _ θ α β) (Category.assoc θ β _).symm)⟩ :
    naturalFamilies M p (op ⦋n + 1⦌))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem valueAt_contractAt {n : ℕ} (i : Fin (n + 1)) (φ : (cotensorObj M p).obj (op ⦋n⦌))
    {m : SimplexCategory} (α : m ⟶ p) (β : m ⟶ ⦋n + 1⦌) :
    valueAt M p (contractAt M i φ) α β =
      valueAt M p φ (collapseBelow ((i : ℕ) + 1) α β) (β ≫ SimplexCategory.σ i) :=
  rfl

/-- An operator moves the collapse. -/
theorem valueAt_map_contractAt {n : ℕ} (i : Fin (n + 1)) (φ : (cotensorObj M p).obj (op ⦋n⦌))
    {l : ℕ} (θ : ⦋l⦌ ⟶ ⦋n + 1⦌) {k : ℕ}
    (h : ∀ j, (θ.toOrderHom j : ℕ) < (i : ℕ) + 1 ↔ (j : ℕ) < k) {m : SimplexCategory}
    (α : m ⟶ p) (β : m ⟶ ⦋l⦌) :
    valueAt M p ((cotensorObj M p).map θ.op (contractAt M i φ)) α β =
      valueAt M p φ (collapseBelow k α β) (β ≫ θ ≫ SimplexCategory.σ i) :=
  (valueAt_map M p θ.op _ α β).trans ((valueAt_contractAt M i φ α _).trans
    (congrArg₂ (valueAt M p φ) (collapseBelow_comp θ h α β) (Category.assoc β θ _)))

variable (p) in
/-- The cotensor contracts onto the constants of the first vertex. -/
noncomputable def cotensorContraction :
    SimplicialObject.Homotopy
      ((PresheafOfModules.toPresheaf _).map
        ((vertexEval (SimplexCategory.const ⦋0⦌ p 0)).app M ≫ (constants p).app M))
      ((PresheafOfModules.toPresheaf _).map (𝟙 ((cotensor p).obj M))) where
  h {n} i := AddCommGrpCat.ofHom (contractAt M i)
  h_zero_comp_δ_zero n := by
    ext φ
    refine cotensor_ext M p fun m α β => ?_
    refine (valueAt_map_contractAt M 0 φ (SimplexCategory.δ 0) (k := 0) (fun j => ?_) α β).trans ?_
    · refine (iff_of_eq (congrArg (· < _) (δ_val 0 j))).trans ?_
      simp
    · refine congrArg₂ (valueAt M p φ) (collapseBelow_zero α β) ?_
      exact (congrArg (β ≫ ·) (SimplexCategory.δ_comp_σ_self (i := (0 : Fin (n + 1))))).trans
        (Category.comp_id β)
  h_last_comp_δ_last n := by
    ext φ
    refine cotensor_ext M p fun m α β => ?_
    refine (valueAt_map_contractAt M (Fin.last n) φ (SimplexCategory.δ (Fin.last (n + 1)))
      (k := n + 1) (fun j => ?_) α β).trans ?_
    · refine (iff_of_eq (congrArg (· < _) (δ_val (Fin.last (n + 1)) j))).trans ?_
      simp [j.isLt]
    · refine (congrArg₂ (valueAt M p φ) ((collapseBelow_of_le le_rfl α β).trans
        (comp_toVertex β (SimplexCategory.const ⦋0⦌ p 0)).symm) ?_).trans
          ((valueAt_natural M p φ β (toVertex ⦋n⦌ (SimplexCategory.const ⦋0⦌ p 0))
            (𝟙 ⦋n⦌)).symm.trans (valueAt_constantsApp M p _ α β).symm)
      exact congrArg (β ≫ ·) (SimplexCategory.δ_comp_σ_succ (i := Fin.last n))
  h_succ_comp_δ_castSucc_of_lt {n} i j hij := by
    ext φ
    refine cotensor_ext M p fun m α β => ?_
    refine (valueAt_map_contractAt M j.succ φ (SimplexCategory.δ i.castSucc) (k := (j : ℕ) + 1)
      (fun t => ?_) α β).trans ?_
    · simp only [Fin.le_def, Fin.val_castSucc] at hij
      refine (iff_of_eq (congrArg (· < _) (δ_val _ t))).trans ?_
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    · exact congrArg (valueAt M p φ _) ((congrArg (β ≫ ·)
        (SimplexCategory.δ_comp_σ_of_le hij)).trans (Category.assoc _ _ _).symm)
  h_succ_comp_δ_castSucc_succ {n} j := by
    ext φ
    refine cotensor_ext M p fun m α β => ?_
    refine (valueAt_map_contractAt M j.succ φ (SimplexCategory.δ j.castSucc.succ)
      (k := (j : ℕ) + 1) (fun t => ?_) α β).trans (Eq.trans ?_
        (valueAt_map_contractAt M j.castSucc φ (SimplexCategory.δ j.castSucc.succ)
          (k := (j : ℕ) + 1) (fun t => ?_) α β).symm)
    · refine (iff_of_eq (congrArg (· < _) (δ_val _ t))).trans ?_
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    · exact congrArg (valueAt M p φ _) (congrArg (β ≫ ·)
        ((SimplexCategory.δ_comp_σ_self (i := j.succ)).trans
          (SimplexCategory.δ_comp_σ_succ (i := j.castSucc)).symm))
    · refine (iff_of_eq (congrArg (· < _) (δ_val _ t))).trans ?_
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
  h_castSucc_comp_δ_succ_of_lt {n} i j hji := by
    ext φ
    refine cotensor_ext M p fun m α β => ?_
    refine (valueAt_map_contractAt M j.castSucc φ (SimplexCategory.δ i.succ) (k := (j : ℕ) + 1)
      (fun t => ?_) α β).trans ?_
    · simp only [Fin.lt_def, Fin.val_castSucc] at hji
      refine (iff_of_eq (congrArg (· < _) (δ_val _ t))).trans ?_
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    · exact congrArg (valueAt M p φ _) ((congrArg (β ≫ ·)
        (SimplexCategory.δ_comp_σ_of_gt hji)).trans (Category.assoc _ _ _).symm)
  h_comp_σ_castSucc_of_le {n} i j hij := by
    ext φ
    refine cotensor_ext M p fun m α β => ?_
    refine (valueAt_map_contractAt M j φ (SimplexCategory.σ i.castSucc) (k := (j : ℕ) + 2)
      (fun t => ?_) α β).trans ?_
    · simp only [Fin.le_def] at hij
      refine (iff_of_eq (congrArg (· < _) (σ_val _ t))).trans ?_
      simp only [Fin.val_castSucc]
      split_ifs <;> omega
    · exact congrArg (valueAt M p φ _) ((congrArg (β ≫ ·)
        (SimplexCategory.σ_comp_σ hij)).trans (Category.assoc _ _ _).symm)
  h_comp_σ_succ_of_lt {n} i j hji := by
    ext φ
    refine cotensor_ext M p fun m α β => ?_
    refine (valueAt_map_contractAt M j φ (SimplexCategory.σ i.succ) (k := (j : ℕ) + 1)
      (fun t => ?_) α β).trans ?_
    · simp only [Fin.le_def] at hji
      refine (iff_of_eq (congrArg (· < _) (σ_val _ t))).trans ?_
      simp only [Fin.val_succ]
      split_ifs <;> omega
    · exact congrArg (valueAt M p φ _) ((congrArg (β ≫ ·)
        (SimplexCategory.σ_comp_σ hji).symm).trans (Category.assoc _ _ _).symm)

end Contraction

section Sums

variable {K L : ModuleComplex A}

/-- A map of levels of sums given by maps of the terms. -/
noncomputable def levelSumMap {q q' : SimplexCategoryᵒᵖ}
    (c : ∀ n, (K.X n).obj q →+ (L.X n).obj q') : (sumModule K).obj q →+ (sumModule L).obj q' :=
  DirectSum.map c

theorem sumPart_levelSumMap {q q' : SimplexCategoryᵒᵖ} (c : ∀ n, (K.X n).obj q →+ (L.X n).obj q')
    (x : (sumModule K).obj q) (n : ℤ) :
    sumPart L q' n (levelSumMap c x) = c n (sumPart K q n x) :=
  (DirectSum.map_apply c n x :)

/-- The parts of a map of levels at a moved element. -/
theorem sumPart_levelSumMap_map {q₀ q q' : SimplexCategoryᵒᵖ} (η : q₀ ⟶ q)
    (c : ∀ n, (K.X n).obj q →+ (L.X n).obj q') (x : (sumModule K).obj q₀) (n : ℤ) :
    sumPart L q' n (levelSumMap c ((sumModule K).map η x)) =
      c n ((K.X n).map η (sumPart K q₀ n x)) :=
  (sumPart_levelSumMap c _ n).trans (congrArg (c n) (sumPart_map K η x n))

/-- A part of a family of homotopies, between levels of the terms. -/
noncomputable abbrev homotopyPart {f g : K ⟶ L}
    (H : ∀ n, SimplicialObject.Homotopy ((PresheafOfModules.toPresheaf _).map (f.f n))
      ((PresheafOfModules.toPresheaf _).map (g.f n))) (t : ℤ) {q : ℕ} (i : Fin (q + 1)) :
    (K.X t).obj (op ⦋q⦌) →+ (L.X t).obj (op ⦋q + 1⦌) :=
  ((H t).h i).hom

/-- Homotopies of the terms sum to a homotopy. -/
noncomputable def sumHomotopy {f g : K ⟶ L}
    (H : ∀ n, SimplicialObject.Homotopy ((PresheafOfModules.toPresheaf _).map (f.f n))
      ((PresheafOfModules.toPresheaf _).map (g.f n))) :
    SimplicialObject.Homotopy ((PresheafOfModules.toPresheaf _).map (sumHom f))
      ((PresheafOfModules.toPresheaf _).map (sumHom g)) where
  h i := AddCommGrpCat.ofHom (levelSumMap fun t => homotopyPart H t i)
  h_zero_comp_δ_zero n := by
    refine AddCommGrpCat.ext fun (x : (sumModule K).obj (op ⦋n⦌)) => ?_
    refine sum_ext L fun t => ?_
    change sumPart L _ t ((sumModule L).map (SimplexCategory.δ 0).op
      (levelSumMap (fun t => homotopyPart H t 0) x)) = sumPart L _ t ((sumHom g).app _ x)
    rw [sumPart_map, sumPart_levelSumMap, sumPart_sumHom]
    exact ConcreteCategory.congr_hom ((H t).h_zero_comp_δ_zero n) _
  h_last_comp_δ_last n := by
    refine AddCommGrpCat.ext fun (x : (sumModule K).obj (op ⦋n⦌)) => ?_
    refine sum_ext L fun t => ?_
    change sumPart L _ t ((sumModule L).map (SimplexCategory.δ (Fin.last (n + 1))).op
      (levelSumMap (fun t => homotopyPart H t (Fin.last n)) x)) = sumPart L _ t ((sumHom f).app _ x)
    rw [sumPart_map, sumPart_levelSumMap, sumPart_sumHom]
    exact ConcreteCategory.congr_hom ((H t).h_last_comp_δ_last n) _
  h_succ_comp_δ_castSucc_of_lt {n} i j hij := by
    refine AddCommGrpCat.ext fun (x : (sumModule K).obj (op ⦋n + 1⦌)) => ?_
    refine sum_ext L fun t => ?_
    change sumPart L _ t ((sumModule L).map (SimplexCategory.δ i.castSucc).op
        (levelSumMap (fun t => homotopyPart H t j.succ) x)) =
      sumPart L _ t (levelSumMap (fun t => homotopyPart H t j)
        ((sumModule K).map (SimplexCategory.δ i).op x))
    rw [sumPart_map, sumPart_levelSumMap]
    rw [sumPart_levelSumMap_map]
    exact ConcreteCategory.congr_hom ((H t).h_succ_comp_δ_castSucc_of_lt i j hij) _
  h_succ_comp_δ_castSucc_succ {n} j := by
    refine AddCommGrpCat.ext fun (x : (sumModule K).obj (op ⦋n + 1⦌)) => ?_
    refine sum_ext L fun t => ?_
    change sumPart L _ t ((sumModule L).map (SimplexCategory.δ j.castSucc.succ).op
        (levelSumMap (fun t => homotopyPart H t j.succ) x)) =
      sumPart L _ t ((sumModule L).map (SimplexCategory.δ j.castSucc.succ).op
        (levelSumMap (fun t => homotopyPart H t j.castSucc) x))
    rw [sumPart_map, sumPart_levelSumMap, sumPart_map, sumPart_levelSumMap]
    exact ConcreteCategory.congr_hom ((H t).h_succ_comp_δ_castSucc_succ j) _
  h_castSucc_comp_δ_succ_of_lt {n} i j hji := by
    refine AddCommGrpCat.ext fun (x : (sumModule K).obj (op ⦋n + 1⦌)) => ?_
    refine sum_ext L fun t => ?_
    change sumPart L _ t ((sumModule L).map (SimplexCategory.δ i.succ).op
        (levelSumMap (fun t => homotopyPart H t j.castSucc) x)) =
      sumPart L _ t (levelSumMap (fun t => homotopyPart H t j)
        ((sumModule K).map (SimplexCategory.δ i).op x))
    rw [sumPart_map, sumPart_levelSumMap]
    rw [sumPart_levelSumMap_map]
    exact ConcreteCategory.congr_hom ((H t).h_castSucc_comp_δ_succ_of_lt i j hji) _
  h_comp_σ_castSucc_of_le {n} i j hij := by
    refine AddCommGrpCat.ext fun (x : (sumModule K).obj (op ⦋n⦌)) => ?_
    refine sum_ext L fun t => ?_
    change sumPart L _ t ((sumModule L).map (SimplexCategory.σ i.castSucc).op
        (levelSumMap (fun t => homotopyPart H t j) x)) =
      sumPart L _ t (levelSumMap (fun t => homotopyPart H t j.succ)
        ((sumModule K).map (SimplexCategory.σ i).op x))
    rw [sumPart_map, sumPart_levelSumMap]
    rw [sumPart_levelSumMap_map]
    exact ConcreteCategory.congr_hom ((H t).h_comp_σ_castSucc_of_le i j hij) _
  h_comp_σ_succ_of_lt {n} i j hji := by
    refine AddCommGrpCat.ext fun (x : (sumModule K).obj (op ⦋n⦌)) => ?_
    refine sum_ext L fun t => ?_
    change sumPart L _ t ((sumModule L).map (SimplexCategory.σ i.succ).op
        (levelSumMap (fun t => homotopyPart H t j) x)) =
      sumPart L _ t (levelSumMap (fun t => homotopyPart H t j.castSucc)
        ((sumModule K).map (SimplexCategory.σ i).op x))
    rw [sumPart_map, sumPart_levelSumMap]
    rw [sumPart_levelSumMap_map]
    exact ConcreteCategory.congr_hom ((H t).h_comp_σ_succ_of_lt i j hji) _

/-- A map with a left inverse whose composite the other way is homotopic to the identity is a
total quasi-isomorphism, and so is the inverse. -/
theorem totalQuasiIsos_of_homotopy {f : K ⟶ L} {g : L ⟶ K} (hfg : f ≫ g = 𝟙 K)
    (H : ∀ n, SimplicialObject.Homotopy ((PresheafOfModules.toPresheaf _).map ((g ≫ f).f n))
      ((PresheafOfModules.toPresheaf _).map ((𝟙 L : L ⟶ L).f n)))
    (hH : ∀ (n : ℤ) (q : ℕ) (i : Fin (q + 1)) (x : (L.X (n + 1)).obj (op ⦋q⦌)),
      (H n).h i ((L.d (n + 1) n).app (op ⦋q⦌) x) =
        (L.d (n + 1) n).app (op ⦋q + 1⦌) ((H (n + 1)).h i x)) :
    totalQuasiIsos A f ∧ totalQuasiIsos A g := by
  have hf : totalQuasiIsos A f := by
    refine ⟨fun y hy => ?_, fun x hx ⟨z, hz⟩ => ?_⟩
    · obtain ⟨w, hw⟩ := exists_totalMap_eq_totalHom_sub (sumDifferential L) (sumDifferential L)
        (sumHomotopy H) (fun q i z => sum_ext L fun n => by
          change sumPart L _ n (levelSumMap (fun t => homotopyPart H t i)
              ((sumDifferential L).app (op ⦋q⦌) z)) =
            sumPart L _ n ((sumDifferential L).app (op ⦋q + 1⦌)
              (levelSumMap (fun t => homotopyPart H t i) z))
          rw [sumPart_levelSumMap, sumPart_sumDifferential, sumPart_sumDifferential, sumPart_levelSumMap]
          exact hH n q i _) y hy
      refine ⟨totalHom _ (sumHom g) y, by rw [← totalHom_sumHom_totalMap, hy, map_zero], w, ?_⟩
      rw [hw, totalHom_sumHom_comp, AddMonoidHom.comp_apply]
      congr 1
      exact DFinsupp.ext fun q => (totalHom_apply _ _ y q).trans
        (congrArg (fun φ : sumModule L ⟶ sumModule L => φ.app (op ⦋q⦌) (y q)) sumHom_id)
    · refine ⟨totalHom _ (sumHom g) z, ?_⟩
      rw [← totalHom_sumHom_totalMap, hz, ← AddMonoidHom.comp_apply, ← totalHom_sumHom_comp, hfg]
      exact DFinsupp.ext fun q => (totalHom_apply _ _ x q).trans
        (congrArg (fun φ : sumModule K ⟶ sumModule K => φ.app (op ⦋q⦌) (x q)) sumHom_id)
  exact ⟨hf, totalQuasiIsos_of_comp hf (hfg ▸ (totalQuasiIsos A).id_mem K)⟩

/-- Cotensor of complexes with a standard simplex. -/
noncomputable abbrev cotensorComplex (p : SimplexCategory) : ModuleComplex A ⥤ ModuleComplex A :=
  (cotensor p).mapHomologicalComplex (ComplexShape.down ℤ)

/-- The constants, for complexes. -/
noncomputable def constantsComplex (p : SimplexCategory) (K : ModuleComplex A) :
    K ⟶ (cotensorComplex p).obj K where
  f n := (constants p).app (K.X n)
  comm' n m _ := ((constants p).naturality (K.d n m)).symm

/-- Evaluation at a vertex, for complexes. -/
noncomputable def vertexEvalComplex {p : SimplexCategory} (v : ⦋0⦌ ⟶ p) (K : ModuleComplex A) :
    (cotensorComplex p).obj K ⟶ K where
  f n := (vertexEval v).app (K.X n)
  comm' n m _ := ((vertexEval v).naturality (K.d n m)).symm

theorem constantsComplex_comp_vertexEvalComplex {p : SimplexCategory} (v : ⦋0⦌ ⟶ p)
    (K : ModuleComplex A) : constantsComplex p K ≫ vertexEvalComplex v K = 𝟙 K :=
  HomologicalComplex.hom_ext _ _ fun n =>
    congrArg (fun η => NatTrans.app η (K.X n)) (constants_comp_vertexEval (A := A) v)

/-- **The constants are total quasi-isomorphisms.** -/
theorem totalQuasiIsos_constants (p : SimplexCategory) (K : ModuleComplex A) :
    totalQuasiIsos A (constantsComplex p K) :=
  (totalQuasiIsos_of_homotopy (constantsComplex_comp_vertexEvalComplex _ K)
    (fun n => cotensorContraction (K.X n) p) fun n q i x =>
      cotensor_ext (K.X n) p fun _ _ _ => rfl).1

/-- **Evaluation at every vertex is a total quasi-isomorphism.** -/
theorem totalQuasiIsos_vertexEval {p : SimplexCategory} (v : ⦋0⦌ ⟶ p) (K : ModuleComplex A) :
    totalQuasiIsos A (vertexEvalComplex v K) := by
  refine totalQuasiIsos_of_comp (totalQuasiIsos_constants p K) ?_
  rw [constantsComplex_comp_vertexEvalComplex]
  exact (totalQuasiIsos A).id_mem K

end Sums

end SimplicialDifferential
