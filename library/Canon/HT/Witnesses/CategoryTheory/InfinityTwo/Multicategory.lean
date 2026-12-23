import Canon.CategoryTheory.InfinityTwo.Multicategory

universe u

open CategoryTheory Simplicial Opposite CategoryTheory.Multicategory

namespace HT.Witnesses.CategoryTheory.InfinityTwo.Multicategory

/-- A list of arrows of a `Prop`-valued relation is determined by its ends. -/
theorem homList_eq {α β : Type*} {R : α → β → Prop} {as : List α} {bs : List β}
    (x y : HomList R as bs) : x = y := by
  induction x with
  | nil => cases y; rfl
  | cons r t ih =>
    cases y with
    | cons r' t' => rw [ih t']

/-- A list of arrows of a `Prop`-valued relation from `List.Forall₂`. -/
def homListOf {α β : Type*} {R : α → β → Prop} : (as : List α) → (bs : List β) →
    List.Forall₂ R as bs → HomList R as bs :=
  fun x0 x1 x2 => match x0, x1, x2 with
  | [], [], _ => .nil
  | _ :: as, _ :: bs, h =>
    .cons (List.forall₂_cons.1 h).1 (homListOf as bs (List.forall₂_cons.1 h).2)
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)

/-- A list of arrows of a `Prop`-valued relation gives `List.Forall₂`. -/
theorem forall₂_of_homList {α β : Type*} {R : α → β → Prop} {as : List α} {bs : List β}
    (x : HomList R as bs) : List.Forall₂ R as bs := by
  induction x with
  | nil => exact .nil
  | cons r _ ih => exact .cons r ih

variable {S : Type u}

attribute [local instance] uliftCategory

/-- The category of operators `(O_S)^⊗`, its objects lifted to the universe of its
morphisms (`OperatorCategory.{v}` asks for a carrier in `Type v` with morphisms in `Type v`). -/
abbrev PairOps (S : Type u) : Type (u + 1) :=
  ULift.{u + 1} (Operators (pairChains S).toMulticategoryStruct)

/-- The projection `(O_S)^⊗ → Δᵒᵖ`. -/
abbrev pairProj (S : Type u) : PairOps S ⥤ SimplexCategoryᵒᵖ :=
  ULift.downFunctor ⋙ Operators.proj (pairChains S)

/-- `(O_S)^⊗` is faithful over `Δᵒᵖ`. -/
theorem hom_ext {X Y : PairOps S} (f g : X ⟶ Y) (h : f.down.1 = g.down.1) : f = g := by
  rcases f with ⟨⟨φ, x⟩⟩
  rcases g with ⟨⟨ψ, y⟩⟩
  dsimp only at h
  subst h
  rw [homList_eq x y]

/-- `hom_ext` through the values of the maps of `Δ`. -/
theorem hom_ext_val {X Y : PairOps S} (f g : X ⟶ Y)
    (h : ∀ j, (f.down.1.toOrderHom j : ℕ) = g.down.1.toOrderHom j) : f = g :=
  hom_ext f g (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => Fin.ext (h j))))

/-- A lift of `f` has the values of `f`. -/
theorem val_of_isHomLift {R T : SimplexCategoryᵒᵖ} (f : R ⟶ T) {a b : PairOps S} (g : a ⟶ b)
    [h : (pairProj S).IsHomLift f g] (j : ℕ) (h₁ : j < b.down.objs.length + 1)
    (h₂ : j < T.unop.len + 1) :
    (g.down.1.toOrderHom ⟨j, h₁⟩ : ℕ) = f.unop.toOrderHom ⟨j, h₂⟩ := by
  cases h
  rfl

/-- A morphism with the values of `f` lifts `f`. -/
theorem isHomLift_of_val {R T : SimplexCategoryᵒᵖ} (f : R ⟶ T) {a b : PairOps S} (g : a ⟶ b)
    (ha : (pairProj S).obj a = R) (hb : (pairProj S).obj b = T)
    (hv : ∀ (j : ℕ) (h₁ : j < b.down.objs.length + 1) (h₂ : j < T.unop.len + 1),
      (g.down.1.toOrderHom ⟨j, h₁⟩ : ℕ) = f.unop.toOrderHom ⟨j, h₂⟩) :
    (pairProj S).IsHomLift f g := by
  subst ha hb
  obtain rfl : f = (pairProj S).map g := Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun j => Fin.ext (hv j.1 j.2 j.2).symm)))
  infer_instance

/-- The `j`-th block of `L` cut by `ψ`. -/
theorem blocks_getElem (L : List (S × S)) {m : ℕ} (ψ : ⦋m⦌ ⟶ ⦋L.length⦌) (j : ℕ) (hj : j < m) :
    (blocks L ψ)[j]'(by simpa [blocks] using hj) =
      (L.take (ψ.toOrderHom ⟨j + 1, show j + 1 < m + 1 by omega⟩)).drop
        (ψ.toOrderHom ⟨j, show j < m + 1 by omega⟩) := by
  simp [blocks]

/-- The one-element window `(L_{a+1})` of `L`. -/
theorem take_drop_single (L : List (S × S)) (a : ℕ) (h : a < L.length) :
    (L.take (a + 1)).drop a = [L[a]] := by
  rw [List.drop_take, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons h]
  rfl

/-- The target of a morphism over `i ↦ p + i` is the window of its source. -/
theorem objs_eq_of_val {X Z : PairOps S} (g : X ⟶ Z) (p : ℕ)
    (hv : ∀ j : Fin (Z.down.objs.length + 1), (g.down.1.toOrderHom j : ℕ) = p + j) :
    p + Z.down.objs.length ≤ X.down.objs.length ∧
      Z.down.objs = (X.down.objs.take (p + Z.down.objs.length)).drop p := by
  have hle : p + Z.down.objs.length ≤ X.down.objs.length := by
    have h1 := hv (Fin.last _)
    have h2 := (g.down.1.toOrderHom (Fin.last _)).2
    simp only [Fin.val_last] at h1
    omega
  refine ⟨hle, List.ext_getElem (by simp; omega) (fun j h₁ h₂ => ?_)⟩
  have hc := (List.forall₂_iff_get.1 (forall₂_of_homList g.down.2)).2 j
    (by simpa [blocks] using h₁) h₁
  simp only [List.get_eq_getElem] at hc
  rw [blocks_getElem _ _ _ h₁, hv, hv] at hc
  simp only [← Nat.add_assoc] at hc
  rw [take_drop_single _ _ (by omega)] at hc
  obtain ⟨e1, e2⟩ := hc
  simp only [List.getElem_drop, List.getElem_take]
  exact Prod.ext e1.symm e2.symm

/-- The chains making a window the target of a morphism over `i ↦ p + i`. -/
theorem chains_of_val (Xs Zs : List (S × S)) (ψ : ⦋Zs.length⦌ ⟶ ⦋Xs.length⦌) (p : ℕ)
    (hv : ∀ j, (ψ.toOrderHom j : ℕ) = p + j)
    (hz : ∀ (j : ℕ) (hj : j < Zs.length) (h' : p + j < Xs.length), Zs[j] = Xs[p + j]) :
    List.Forall₂ (pairChains S).Hom (blocks Xs ψ) Zs := by
  have hle : p + Zs.length ≤ Xs.length := by
    have h1 := hv (Fin.last _)
    have h2 := (ψ.toOrderHom (Fin.last _)).2
    simp only [Fin.val_last] at h1
    omega
  refine List.forall₂_iff_get.2 ⟨by simp [blocks], fun j h₁ h₂ => ?_⟩
  simp only [List.get_eq_getElem]
  rw [blocks_getElem _ _ _ h₂, hv, hv]
  simp only [← Nat.add_assoc]
  rw [take_drop_single _ _ (by omega), hz j h₂ (by omega)]
  exact ⟨rfl, rfl⟩

/-- In `(O_S)^⊗`, every morphism over a map `i ↦ p + i` (an inert map) is coCartesian. -/
theorem isCocartesian_of_val {R T : SimplexCategoryᵒᵖ} (f : R ⟶ T) {X Y : PairOps S} (g : X ⟶ Y)
    [hg : (pairProj S).IsHomLift f g] (p : ℕ) (hf : ∀ j, (f.unop.toOrderHom j : ℕ) = p + j) :
    (pairProj S).IsCocartesian f g := by
  refine ⟨fun {b'} φ' hφ' => ?_⟩
  have hb : (pairProj S).obj Y = T := IsHomLift.codomain_eq (pairProj S) f g
  have hb' : (pairProj S).obj b' = T := IsHomLift.codomain_eq (pairProj S) f φ'
  have hT : T.unop.len = Y.down.objs.length := (congrArg (fun R => R.unop.len) hb).symm
  have hT' : T.unop.len = b'.down.objs.length := (congrArg (fun R => R.unop.len) hb').symm
  have hvg : ∀ j : Fin (Y.down.objs.length + 1), (g.down.1.toOrderHom j : ℕ) = p + j := fun j =>
    (val_of_isHomLift f g j.1 j.2 (by omega)).trans (hf _)
  have hvφ : ∀ j : Fin (b'.down.objs.length + 1), (φ'.down.1.toOrderHom j : ℕ) = p + j := fun j =>
    (val_of_isHomLift f φ' j.1 j.2 (by omega)).trans (hf _)
  have hobjs : Y.down.objs = b'.down.objs := by
    rw [(objs_eq_of_val g p hvg).2, (objs_eq_of_val φ' p hvφ).2, ← hT, ← hT']
  obtain rfl : Y = b' := by
    rcases Y with ⟨⟨Ly⟩⟩
    rcases b' with ⟨⟨Lb⟩⟩
    simp only at hobjs
    subst hobjs
    rfl
  refine ⟨𝟙 Y, ⟨IsHomLift.id hb, ?_⟩, fun χ ⟨hχ, _⟩ => ?_⟩
  · rw [Category.comp_id]
    exact hom_ext_val _ _ fun j => (hvg j).trans (hvφ j).symm
  · exact hom_ext_val _ _ fun j => (val_of_isHomLift (h := hχ) (𝟙 T) χ j.1 j.2
      (by rw [hT]; exact j.2)).trans rfl

/-- The values of `subinterval p l : [l] → [n]`. -/
theorem subinterval_val {n : ℕ} (p l : ℕ) (h : p + l ≤ n) (j : Fin (l + 1)) :
    ((SimplexCategory.subinterval p l h).toOrderHom j : ℕ) = j + p :=
  rfl

/-- The values of `mkOfSucc i : [1] → [n]`. -/
theorem mkOfSucc_val {n : ℕ} (i : Fin n) (j : Fin 2) :
    ((SimplexCategory.mkOfSucc i).toOrderHom j : ℕ) = i + j := by
  fin_cases j <;> rfl

/-- A sub-window of a window of `L` is a window of `L`. -/
theorem take_drop_window {α : Type*} (L Ys : List α) (p a b : ℕ)
    (hY : Ys = (L.take (p + Ys.length)).drop p) (hb : b ≤ Ys.length) :
    (Ys.take b).drop a = (L.take (p + b)).drop (p + a) := by
  have hn := congrArg List.length hY
  simp only [List.length_drop, List.length_take] at hn
  rw [hY]
  refine List.ext_getElem (by simp only [List.length_drop, List.length_take]; omega)
    fun i h₁ h₂ => ?_
  simp only [List.getElem_drop, List.getElem_take]
  congr 1
  omega

/-- In `(O_S)^⊗`, every morphism over a map `i ↦ p + i` (an inert map) is strongly
coCartesian: a morphism out of its source over `f ≫ h` factors through it over `h`, uniquely. -/
theorem isStronglyCocartesian_of_val {R T : SimplexCategoryᵒᵖ} (f : R ⟶ T) {X Y : PairOps S}
    (g : X ⟶ Y) [hg : (pairProj S).IsHomLift f g] (p : ℕ)
    (hf : ∀ j, (f.unop.toOrderHom j : ℕ) = p + j) :
    (pairProj S).IsStronglyCocartesian f g := by
  obtain rfl : (pairProj S).obj Y = T := IsHomLift.codomain_eq (pairProj S) f g
  have hvg : ∀ j : Fin (Y.down.objs.length + 1), (g.down.1.toOrderHom j : ℕ) = p + j := fun j =>
    (val_of_isHomLift f g j.1 j.2 j.2).trans (hf _)
  have hY := (objs_eq_of_val g p hvg).2
  refine ⟨fun {b'} h φ' hφ' => ?_⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ : ⦋b'.down.objs.length⦌ ⟶ ⦋Y.down.objs.length⦌, ψ.op = h :=
    ⟨h.unop, rfl⟩
  have hφv : ∀ j : Fin (b'.down.objs.length + 1),
      (φ'.down.1.toOrderHom j : ℕ) = p + (ψ.toOrderHom j : ℕ) := fun j =>
    (val_of_isHomLift (h := hφ') (f ≫ ψ.op) φ' j.1 j.2 j.2).trans (hf _)
  have hch : List.Forall₂ (pairChains S).Hom (blocks Y.down.objs ψ) b'.down.objs := by
    have hbl : blocks Y.down.objs ψ = blocks X.down.objs φ'.down.1 := by
      refine List.ext_getElem (by simp [blocks]) fun j h₁ _ => ?_
      have hj : j < b'.down.objs.length := by simpa [blocks] using h₁
      rw [blocks_getElem _ _ _ hj, blocks_getElem _ _ _ hj, hφv, hφv]
      exact take_drop_window _ _ _ _ _ hY (Nat.le_of_lt_succ (Fin.is_lt _))
    rw [hbl]
    exact forall₂_of_homList φ'.down.2
  let χ : Y ⟶ b' := ⟨⟨ψ, homListOf _ _ hch⟩⟩
  refine ⟨χ, ⟨isHomLift_of_val ψ.op χ rfl rfl fun _ _ _ => rfl, ?_⟩, fun χ' ⟨hχ', _⟩ => ?_⟩
  · refine hom_ext_val _ _ fun j => ?_
    change (g.down.1.toOrderHom (ψ.toOrderHom j) : ℕ) = _
    rw [hvg, hφv]
  · exact hom_ext_val _ _ fun j => val_of_isHomLift (h := hχ') ψ.op χ' j.1 j.2 j.2

/-- The category of operators `(O_S)^⊗ → Δᵒᵖ` of the multicategory `O_S` satisfies (i)–(iii) of
`Cat^mult_{/Δᵒᵖ}`. See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads,
Definition 2.2.4. -/
theorem isOperatorCategory_pairProj : (pairProj S).IsOperatorCategory := by
  refine ⟨?_, ?_, ?_⟩
  · intro X R f hf
    obtain ⟨p, hp, hfp⟩ := hf
    obtain ⟨⟨m⟩⟩ := R
    change p + m ≤ X.down.objs.length at hp
    obtain ⟨Y, hYm, hY⟩ : ∃ Y : PairOps S, Y.down.objs.length = m ∧
        Y.down.objs = (X.down.objs.take (p + m)).drop p :=
      ⟨⟨⟨_⟩⟩, by simp only [List.length_drop, List.length_take]; omega, rfl⟩
    subst hYm
    have hv : ∀ j, (f.unop.toOrderHom j : ℕ) = p + j := fun j => by
      rw [hfp]; exact (subinterval_val _ _ _ _).trans (Nat.add_comm _ _)
    let g : X ⟶ Y := ⟨⟨f.unop, homListOf _ _ (chains_of_val _ _ f.unop p hv
      (fun j hj h' => by rw [List.getElem_of_eq hY]; simp))⟩⟩
    have : (pairProj S).IsHomLift f g := IsHomLift.map (p := pairProj S) g
    exact ⟨Y, g, isStronglyCocartesian_of_val f g p hv⟩
  · intro m c hc
    have hc1 : ∀ i, (c i).down.objs.length = 1 := fun i => congrArg (fun R => R.unop.len) (hc i)
    let Y : PairOps S := ⟨⟨List.ofFn fun i => (c i).down.objs[0]'(by rw [hc1]; omega)⟩⟩
    have hY : Y.down.objs.length = m := List.length_ofFn
    have hYo : (pairProj S).obj Y = op ⦋m⦌ := by rw [← hY]; rfl
    let e : ∀ i, Y ⟶ c i := fun i =>
      ⟨⟨SimplexCategory.subinterval (n := Y.down.objs.length) i.1 (c i).down.objs.length
          (by have := hc1 i; have := i.2; omega),
        homListOf _ _ (chains_of_val _ _ _ i.1 (fun j => by rw [subinterval_val]; omega)
          (fun j hj h' => by
            obtain rfl : j = 0 := by rw [hc1] at hj; omega
            simp [Y]))⟩⟩
    refine ⟨Y, e, hYo, fun i => ?_⟩
    have : (pairProj S).IsHomLift (SimplexCategory.mkOfSucc i).op (e i) :=
      isHomLift_of_val _ _ hYo (hc i) fun j h₁ h₂ =>
        (Nat.add_comm j i).trans (mkOfSucc_val i ⟨j, h₂⟩).symm
    exact isStronglyCocartesian_of_val (SimplexCategory.mkOfSucc i).op (e i) i.1 (mkOfSucc_val i)
  · intro m Y c e hY he X R φ g hX hg
    subst hX
    have hYm : Y.down.objs.length = m := congrArg (fun R => R.unop.len) hY
    subst hYm
    obtain ⟨ψ, rfl⟩ : ∃ ψ : ⦋Y.down.objs.length⦌ ⟶ ⦋X.down.objs.length⦌, ψ.op = φ := ⟨φ.unop, rfl⟩
    have hc1 : ∀ i, (c i).down.objs.length = 1 := fun i => congrArg (fun R => R.unop.len)
      (IsHomLift.codomain_eq (pairProj S) (SimplexCategory.mkOfSucc i).op (e i))
    have hev : ∀ i (j : Fin ((c i).down.objs.length + 1)),
        ((e i).down.1.toOrderHom j : ℕ) = i + j :=
      fun i j => (val_of_isHomLift (SimplexCategory.mkOfSucc i).op (e i) j.1 j.2
        (show (j : ℕ) < 2 by have := j.2; have := hc1 i; omega)).trans (mkOfSucc_val i _)
    have hgv : ∀ i (j : Fin ((c i).down.objs.length + 1)), ((g i).down.1.toOrderHom j : ℕ) =
        ψ.toOrderHom ⟨i + j, by
          show (i : ℕ) + j < Y.down.objs.length + 1
          have := j.2; have := hc1 i; have := i.2; omega⟩ := fun i j => by
      rw [val_of_isHomLift (h := hg i) (ψ.op ≫ (SimplexCategory.mkOfSucc i).op) (g i) j.1 j.2
        (show (j : ℕ) < 2 by have := j.2; have := hc1 i; omega)]
      simp only [unop_comp, Quiver.Hom.unop_op, SimplexCategory.comp_toOrderHom,
        OrderHom.comp_coe, Function.comp_apply]
      congr 2
      exact Fin.ext (mkOfSucc_val i _)
    have hch : List.Forall₂ (pairChains S).Hom (blocks X.down.objs ψ) Y.down.objs := by
      refine List.forall₂_iff_get.2 ⟨by simp [blocks], fun k h₁ h₂ => ?_⟩
      let i : Fin Y.down.objs.length := ⟨k, h₂⟩
      have hgi := (List.forall₂_iff_get.1 (forall₂_of_homList (g i).down.2)).2 0
        (by simp [blocks, hc1]) (by rw [hc1]; omega)
      have hci : (c i).down.objs[0]'(by rw [hc1]; omega) = Y.down.objs[k] := by
        rw [List.getElem_of_eq (objs_eq_of_val (e i) k (hev i)).2]
        simp [List.getElem_drop, List.getElem_take]
      simp only [List.get_eq_getElem] at hgi ⊢
      rw [hci, blocks_getElem _ _ _ (by rw [hc1]; omega), hgv, hgv] at hgi
      rw [blocks_getElem _ _ _ h₂]
      simpa [i] using hgi
    let h : X ⟶ Y := ⟨⟨ψ, homListOf _ _ hch⟩⟩
    refine ⟨h, ⟨IsHomLift.map (p := pairProj S) h, fun i => ?_⟩, fun h' hh' => ?_⟩
    · refine hom_ext_val _ _ fun j => ?_
      change (ψ.toOrderHom ((e i).down.1.toOrderHom j) : ℕ) = _
      rw [hgv]
      congr 2
      exact Fin.ext (hev i j)
    · obtain ⟨hh'1, -⟩ := hh'
      exact hom_ext_val h' h fun j => val_of_isHomLift (h := hh'1) ψ.op h' j.1 j.2 j.2

/-- The category of operators `(O_S)^⊗ → Δᵒᵖ` of the multicategory `O_S`, as an object of
`Cat^mult_{/Δᵒᵖ}`. See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads,
Definition 2.2.4 (pdf p. 9). Catalogue:
ht-def-the-subcategory-cat-mult-op-characterizing-categories-of-ope. -/
def pairChainsOperatorCategory (S : Type u) : OperatorCategory.{u + 1} where
  carrier := PairOps S
  proj := pairProj S
  isOperatorCategory := isOperatorCategory_pairProj

/-- `(O_Bool)^⊗ → Δᵒᵖ`, an object of `Cat^mult_{/Δᵒᵖ}` whose fibre over `[n]` is the set of lists
of `n` pairs of Booleans (four objects over `[1]`, one over `[0]`): the category of operators of
the multicategory `O_S` of Gepner–Haugseng §2.1 at `S = Bool`, the multicategory whose algebras
are the enriched categories with object set `Bool`. See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric
∞-operads, Definition 2.2.4 (pdf p. 9). Catalogue:
ht-def-the-subcategory-cat-mult-op-characterizing-categories-of-ope. -/
def boolPairChainsOperatorCategory : OperatorCategory.{1} := pairChainsOperatorCategory Bool

/-- The fibre of `(O_Bool)^⊗` over `[1]` is not a point: `((false, true))` and `((true, false))`
lie over `[1]` and no morphism over `id_[1]` joins them (a chain of length one is its pair). -/
theorem boolPairChains_fibre_one :
    (pairProj Bool).obj ⟨⟨[(false, true)]⟩⟩ = op ⦋1⦌ ∧
      (pairProj Bool).obj ⟨⟨[(true, false)]⟩⟩ = op ⦋1⦌ ∧
      ∀ f : (⟨⟨[(false, true)]⟩⟩ : PairOps Bool) ⟶ ⟨⟨[(true, false)]⟩⟩,
        ¬ (pairProj Bool).IsHomLift (𝟙 (op ⦋1⦌)) f := by
  refine ⟨rfl, rfl, fun f hf => ?_⟩
  have hv : ∀ j : Fin 2, (f.down.1.toOrderHom j : ℕ) = 0 + j := fun j =>
    (val_of_isHomLift (h := hf) (𝟙 (op ⦋1⦌)) f j.1 j.2 j.2).trans (Nat.zero_add _).symm
  have := (objs_eq_of_val f 0 hv).2
  simp at this

end HT.Witnesses.CategoryTheory.InfinityTwo.Multicategory
