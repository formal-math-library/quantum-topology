import Canon.Lemmas.InfinityCat.CardinalFiltered
import Canon.Lemmas.InfinityCat.RightFibrationDeformation
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Simplices with a further last vertex

The slice of a simplicial set over a vertex `z`, in the model whose simplices are the simplices with
a further last vertex `z`.

## Main definitions

* `ComplementaryLemmas.InducedTuple.slice`: the slice, with the forgetful map `body` and the map `sliceMap`
  of slices that a map of simplicial sets gives.

## Main results

* `ComplementaryLemmas.InducedTuple.exists_horn_of_boundary`: a boundary in the slice is a horn.
* `ComplementaryLemmas.InducedTuple.isRightFibration_toBase`: the slice of the source of an inner fibration
  is a right fibration over the slice of the target.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.InducedTuple

open InfinityCat (snoc snoc_castSucc snoc_last)

variable {O S : SSet.{u}}

/-- The operator which omits the further vertex. -/
def init (X : SimplexCategory) : X ⟶ ⦋X.len + 1⦌ :=
  SimplexCategory.Hom.mk (show Fin (X.len + 1) →o Fin (X.len + 1 + 1) from
    Fin.castSuccOrderEmb.toOrderHom)

/-- The operator which picks the further vertex. -/
abbrev atLast (X : SimplexCategory) : ⦋0⦌ ⟶ ⦋X.len + 1⦌ :=
  SimplexCategory.const ⦋0⦌ ⦋X.len + 1⦌ (Fin.last (X.len + 1))

theorem hom_ext_last {X Y : SimplexCategory} {f g : ⦋X.len + 1⦌ ⟶ Y}
    (h : ∀ a : Fin (X.len + 1), f.toOrderHom a.castSucc = g.toOrderHom a.castSucc)
    (h' : f.toOrderHom (Fin.last (X.len + 1)) = g.toOrderHom (Fin.last (X.len + 1))) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => by
    induction a using Fin.lastCases with
    | last => exact h'
    | cast a => exact h a))

theorem snoc_id (X : SimplexCategory) : snoc (𝟙 X) = 𝟙 _ :=
  hom_ext_last (fun a => snoc_castSucc _ a) (snoc_last _)

theorem snoc_comp {X Y Z : SimplexCategory} (θ : Z ⟶ Y) (ψ : Y ⟶ X) :
    snoc (θ ≫ ψ) = snoc θ ≫ snoc ψ :=
  hom_ext_last
    (fun a => (snoc_castSucc _ a).trans
      ((congrArg (snoc ψ).toOrderHom (snoc_castSucc θ a)).trans (snoc_castSucc ψ _)).symm)
    ((snoc_last _).trans ((congrArg (snoc ψ).toOrderHom (snoc_last θ)).trans (snoc_last ψ)).symm)

theorem init_comp_snoc {X Y : SimplexCategory} (θ : Y ⟶ X) : init Y ≫ snoc θ = θ ≫ init X :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => snoc_castSucc θ a))

theorem atLast_comp_snoc {X Y : SimplexCategory} (θ : Y ⟶ X) : atLast Y ≫ snoc θ = atLast X :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => snoc_last θ))

theorem init_mk (n : ℕ) : init ⦋n⦌ = SimplexCategory.δ (Fin.last (n + 1)) :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => (Fin.succAbove_last_apply a).symm))

theorem snoc_δ {n : ℕ} (i : Fin (n + 2)) :
    snoc (SimplexCategory.δ i) = SimplexCategory.δ i.castSucc :=
  hom_ext_last (X := ⦋n⦌)
    (fun a => (snoc_castSucc _ a).trans (Fin.castSucc_succAbove_castSucc).symm)
    ((snoc_last _).trans (Fin.succAbove_ne_last_last (Fin.castSucc_lt_last i).ne).symm)

/-- The simplicial set whose simplices are those of `O` with a further last vertex, which is
`z`. -/
def slice (z : O _⦋0⦌) : SSet.{u} where
  obj Δ := {x : O.obj (op ⦋Δ.unop.len + 1⦌) // O.map (atLast Δ.unop).op x = z}
  map θ := ↾fun x => ⟨O.map (snoc θ.unop).op x.1, by
    rw [← Functor.map_comp_apply, ← op_comp, atLast_comp_snoc]; exact x.2⟩
  map_id Δ := by
    ext x
    change O.map (snoc (𝟙 Δ.unop)).op x.1 = x.1
    rw [snoc_id]
    exact O.map_id_apply _ _
  map_comp θ ψ := by
    ext x
    change O.map (snoc (ψ.unop ≫ θ.unop)).op x.1 = _
    rw [snoc_comp, op_comp, Functor.map_comp_apply]
    rfl

/-- The simplex without the further vertex. -/
def body (z : O _⦋0⦌) : slice z ⟶ O where
  app Δ := ↾fun x => O.map (init Δ.unop).op x.1
  naturality Δ Δ' θ := by
    ext x
    change O.map (init Δ'.unop).op (O.map (snoc θ.unop).op x.1) =
      O.map θ (O.map (init Δ.unop).op x.1)
    rw [← Functor.map_comp_apply, ← op_comp, init_comp_snoc, op_comp, Functor.map_comp_apply]
    rfl

/-- A map of simplicial sets acts on simplices with a further vertex. -/
def sliceMap (q : O ⟶ S) (z : O _⦋0⦌) : slice z ⟶ slice (q.app _ z) where
  app Δ := ↾fun x => ⟨q.app _ x.1, by
    rw [← NatTrans.naturality_apply, x.2]⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (NatTrans.naturality_apply q (snoc θ.unop).op x.1)

theorem sliceMap_body (q : O ⟶ S) (z : O _⦋0⦌) : sliceMap q z ≫ body _ = body z ≫ q := by
  ext Δ x
  exact (NatTrans.naturality_apply q (init Δ.unop).op x.1).symm

/-- A simplex of `Δ[m]` followed by the further vertex of `Δ[m + 1]`. -/
def cone {m : ℕ} {Δ : SimplexCategoryᵒᵖ} (s : (Δ[m] : SSet.{u}).obj Δ) :
    (Δ[m + 1] : SSet.{u}).obj (op ⦋Δ.unop.len + 1⦌) :=
  stdSimplex.objEquiv.symm (snoc (stdSimplex.objEquiv s))

section Faces

variable {z : O _⦋0⦌} {k : ℕ} {L : (Δ[k + 1] : SSet.{u}).Subcomplex}
  (κ : (L : SSet.{u}) ⟶ slice z)

/-- Two faces of a map to the slice agree where they meet, the further vertex included. -/
theorem δ_comm {a b : Fin (k + 1)} (hab : a ≤ b) {x y : (L : SSet.{u}) _⦋k⦌}
    (hx : x.1 = stdSimplex.objEquiv.symm (SimplexCategory.δ a.castSucc))
    (hy : y.1 = stdSimplex.objEquiv.symm (SimplexCategory.δ b.succ)) :
    O.δ b.castSucc (κ.app _ x).1 = O.δ a.castSucc (κ.app _ y).1 := by
  cases k with
  | zero =>
    have h : ∀ x : (slice z) _⦋0⦌, ∀ c : Fin 1, O.δ c.castSucc x.1 = z := fun x c => by
      refine Eq.trans ?_ x.2
      refine congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => O.map θ.op x.1)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
      obtain rfl : c = 0 := Subsingleton.elim _ _
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    rw [h, h]
  | succ k =>
    have h : ∀ (x : (slice z) _⦋k + 1⦌) (c : Fin (k + 2)),
        O.δ c.castSucc x.1 = ((slice z).δ c x).1 := fun x c => by
      change O.map _ x.1 = O.map _ x.1
      rw [show SimplexCategory.δ c.castSucc = snoc (SimplexCategory.δ c) from (snoc_δ c).symm]
      rfl
    rw [h, h]
    refine ((congrArg Subtype.val (δ_naturality_apply κ b _)).symm.trans
      (congrArg (fun y => (κ.app _ y).1) (Subtype.ext ?_))).trans
      (congrArg Subtype.val (δ_naturality_apply κ a _))
    change (Δ[k + 1 + 1] : SSet.{u}).δ b x.1 = (Δ[k + 1 + 1] : SSet.{u}).δ a y.1
    rw [hx, hy]
    exact congrArg stdSimplex.objEquiv.symm (SimplexCategory.δ_comp_δ hab).symm

/-- A map with the faces of a map to the slice has its values on all simplices of these faces. -/
theorem app_cone {M : (Δ[k + 2] : SSet.{u}).Subcomplex} (σ : (M : SSet.{u}) ⟶ O) (j : Fin (k + 2))
    {x : (L : SSet.{u}) _⦋k⦌} (hx : x.1 = stdSimplex.objEquiv.symm (SimplexCategory.δ j))
    (g : Δ[k + 1] ⟶ (M : SSet.{u})) (hg : g ≫ M.ι = stdSimplex.δ j.castSucc)
    (hσ : g ≫ σ = yonedaEquiv.symm (κ.app _ x).1) {Δ : SimplexCategoryᵒᵖ} (r : Δ.unop ⟶ ⦋k⦌)
    {s : (L : SSet.{u}).obj Δ} {t : (M : SSet.{u}).obj (op ⦋Δ.unop.len + 1⦌)}
    (hs : s.1 = stdSimplex.objEquiv.symm (r ≫ SimplexCategory.δ j)) (ht : t.1 = cone s.1) :
    σ.app _ t = (κ.app _ s).1 := by
  obtain rfl : s = (L : SSet.{u}).map r.op x := Subtype.ext (hs.trans (by
    change _ = (Δ[k + 1] : SSet.{u}).map r.op x.1
    rw [hx]
    rfl))
  obtain rfl : t = g.app _ (stdSimplex.objEquiv.symm (snoc r)) := Subtype.ext (ht.trans (by
    change _ = (g ≫ M.ι).app _ _
    rw [hg, hs]
    exact congrArg stdSimplex.objEquiv.symm
      ((snoc_comp r (SimplexCategory.δ j)).trans (congrArg (snoc r ≫ ·) (snoc_δ j)))))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) _).trans ?_
  refine (yonedaEquiv_symm_app_objEquiv_symm _ _).trans ?_
  exact (congrArg Subtype.val (NatTrans.naturality_apply κ r.op x)).symm

end Faces

/-- A map from the boundary to the slice over `z` is a horn with last vertex `z`. -/
theorem exists_horn_of_boundary {z : O _⦋0⦌} {k : ℕ} (κ : (∂Δ[k + 1] : SSet.{u}) ⟶ slice z) :
    ∃ σ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) ⟶ O,
      ∀ (Δ : SimplexCategoryᵒᵖ) (s : (∂Δ[k + 1] : SSet.{u}).obj Δ)
        (t : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}).obj (op ⦋Δ.unop.len + 1⦌)),
        t.1 = cone s.1 → σ.app _ t = (κ.app _ s).1 := by
  let face (j : Fin (k + 2)) : (∂Δ[k + 1] : SSet.{u}) _⦋k⦌ := yonedaEquiv (boundary.ι j)
  let f : ∀ j : Fin (k + 3), j ≠ Fin.last (k + 2) → (Δ[k + 1] ⟶ O) := fun j hj =>
    yonedaEquiv.symm (κ.app _ (face (j.castPred hj))).1
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j l hj hl hjl
    obtain ⟨a, b, hab, rfl, rfl⟩ : ∃ a b : Fin (k + 1), a ≤ b ∧ j = a.castSucc.castSucc ∧
        l = b.succ.castSucc := by
      have hj' : (j : ℕ) < l := hjl
      have hl' : (l : ℕ) < k + 2 := Fin.val_lt_last hl
      exact ⟨⟨j, by omega⟩, ⟨l - 1, by omega⟩, Fin.le_def.2 (by simp; omega), rfl,
        Fin.ext (by simp; omega)⟩
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ (δ_comm κ hab rfl rfl)
  refine ⟨hf.desc, fun Δ s t ht => ?_⟩
  obtain ⟨j, r, hr⟩ := SimplexCategory.eq_comp_δ_of_not_surjective (stdSimplex.objEquiv s.1) s.2
  exact app_cone κ hf.desc j (x := face j) rfl _ (horn.ι_ι _ _ (Fin.castSucc_lt_last j).ne)
    (hf.ι_desc _ _) r (stdSimplex.objEquiv.injective hr) ht

/-- A simplex of the boundary followed by the further vertex lies in the horn at that vertex. -/
theorem cone_mem_horn {k : ℕ} {Δ : SimplexCategoryᵒᵖ} (s : (∂Δ[k + 1] : SSet.{u}).obj Δ) :
    cone s.1 ∈ (Λ[k + 2, Fin.last (k + 2)] : (Δ[k + 2] : SSet.{u}).Subcomplex).obj
      (op ⦋Δ.unop.len + 1⦌) := by
  obtain ⟨j, r, hr⟩ := SimplexCategory.eq_comp_δ_of_not_surjective (stdSimplex.objEquiv s.1) s.2
  have h : cone s.1 = ((horn.ι (Fin.last (k + 2)) j.castSucc (Fin.castSucc_lt_last j).ne).app _
      (stdSimplex.objEquiv.symm (snoc r))).1 := by
    refine (congrArg stdSimplex.objEquiv.symm ((congrArg snoc hr).trans
      ((snoc_comp r (SimplexCategory.δ j)).trans (congrArg (snoc r ≫ ·) (snoc_δ j)))))
  rw [h]
  exact Subtype.mem _

/-- A horn given by a map from the boundary to the slice restricts to the simplices of that map
without the further vertex. -/
theorem app_init {z : O _⦋0⦌} {k : ℕ} {κ : (∂Δ[k + 1] : SSet.{u}) ⟶ slice z}
    {σ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) ⟶ O}
    (hσ : ∀ (Δ : SimplexCategoryᵒᵖ) (s : (∂Δ[k + 1] : SSet.{u}).obj Δ)
      (t : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}).obj (op ⦋Δ.unop.len + 1⦌)),
      t.1 = cone s.1 → σ.app _ t = (κ.app _ s).1)
    {Δ : SimplexCategoryᵒᵖ} (s : (∂Δ[k + 1] : SSet.{u}).obj Δ)
    (t : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}).obj Δ)
    (ht : t.1 = (stdSimplex.δ (Fin.last (k + 2))).app Δ s.1) :
    σ.app _ t = (κ ≫ body z).app _ s := by
  obtain rfl : t = (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}).map (init Δ.unop).op
      ⟨cone s.1, cone_mem_horn s⟩ := Subtype.ext (ht.trans (by
    refine congrArg stdSimplex.objEquiv.symm (Eq.trans ?_ (init_comp_snoc _).symm)
    exact congrArg (stdSimplex.objEquiv s.1 ≫ ·) (init_mk (k + 1)).symm))
  refine (NatTrans.naturality_apply σ _ _).trans ?_
  exact congrArg (O.map (init Δ.unop).op) (hσ Δ s _ rfl)

/-- Maps from the horn at the last vertex agree if they do on the simplices of the boundary followed
by the further vertex. -/
theorem horn_hom_ext {X : SSet.{u}} {k : ℕ}
    {f f' : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) ⟶ X}
    (h : ∀ (s : (∂Δ[k + 1] : SSet.{u}) _⦋k⦌),
      f.app _ ⟨cone s.1, cone_mem_horn s⟩ = f'.app _ ⟨cone s.1, cone_mem_horn s⟩) : f = f' := by
  refine horn.hom_ext' fun j hj => ?_
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
  apply SSet.yonedaEquiv.injective
  have e : SSet.yonedaEquiv (horn.ι (Fin.last (k + 2)) j.castSucc hj) =
      ⟨cone (SSet.yonedaEquiv (boundary.ι j)).1, cone_mem_horn _⟩ :=
    Subtype.ext (congrArg stdSimplex.objEquiv.symm (snoc_δ j).symm)
  rw [yonedaEquiv_comp, yonedaEquiv_comp, e]
  exact h _

/-- The slice over `z` over the base: a simplex without the further vertex, and the image in `S`
with it. -/
def toBase (q : O ⟶ S) (z : O _⦋0⦌) : slice z ⟶ Limits.pullback q (body (q.app _ z)) :=
  Limits.pullback.lift (body z) (sliceMap q z) (sliceMap_body q z).symm

theorem isRightFibration_toBase (q : O ⟶ S) [InnerFibration q] (z : O _⦋0⦌) :
    InfinityCat.IsRightFibration (toBase q z) := by
  intro n i hi κ τ h
  let ω : Δ[n + 1] ⟶ O := τ ≫ Limits.pullback.fst _ _
  let v : (slice (q.app _ z)) _⦋n + 1⦌ := yonedaEquiv (τ ≫ Limits.pullback.snd _ _)
  have hω : κ ≫ body z = Λ[n + 1, i].ι ≫ ω := by
    rw [← Category.assoc, ← h, Category.assoc, toBase, Limits.pullback.lift_fst]
  have hv : κ ≫ sliceMap q z = Λ[n + 1, i].ι ≫ yonedaEquiv.symm v := by
    rw [Equiv.symm_apply_apply, ← Category.assoc, ← h, Category.assoc, toBase,
      Limits.pullback.lift_snd]
  let face (j : Fin (n + 2)) (hj : j ≠ i) : (Λ[n + 1, i] : SSet.{u}) _⦋n⦌ :=
    yonedaEquiv (horn.ι i j hj)
  let f : ∀ j : Fin (n + 3), j ≠ i.castSucc → (Δ[n + 1] ⟶ O) := fun j hj =>
    if h : j = Fin.last (n + 2) then ω else
      yonedaEquiv.symm (κ.app _ (face (j.castPred h) fun e => hj (by
        rw [← e, Fin.castSucc_castPred]))).1
  have hcast : ∀ (j : Fin (n + 2)) (hj : j ≠ i), f j.castSucc (Fin.castSucc_injective _ |>.ne hj) =
      yonedaEquiv.symm (κ.app _ (face j hj)).1 := fun j hj => dif_neg (Fin.castSucc_lt_last j).ne
  have hlast : f (Fin.last (n + 2)) (Fin.castSucc_lt_last i).ne' = ω := dif_pos rfl
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j l hj hl hjl
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hjl)
    have hj' : j ≠ i := fun e => hj (congrArg _ e)
    rw [hcast j hj', stdSimplex.δ_comp_yonedaEquiv_symm]
    induction l using Fin.lastCases with
    | last =>
      rw [hlast, Equiv.symm_apply_eq]
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hω _) (face j hj'))
      exact congrArg (fun θ : ⦋n⦌ ⟶ ⦋n + 1⦌ => O.map θ.op (κ.app _ (face j hj')).1) (init_mk n).symm
    | cast l =>
      have hl' : l ≠ i := fun e => hl (congrArg _ e)
      rw [hcast l hl', stdSimplex.δ_comp_yonedaEquiv_symm]
      have hjl' : j < l := Fin.castSucc_lt_castSucc_iff.1 hjl
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hjl')
      obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hjl')
      exact congrArg _ (δ_comm κ (Fin.castSucc_lt_succ_iff.1 hjl') rfl rfl)
  have hface : ∀ (j : Fin (n + 2)) (x : (slice (q.app _ z)) _⦋n + 1⦌),
      S.δ j.castSucc x.1 = ((slice (q.app _ z)).δ j x).1 := fun j x =>
    congrArg (fun θ : ⦋n + 1⦌ ⟶ ⦋n + 2⦌ => S.map θ.op x.1) (snoc_δ j).symm
  have sq : CommSq hf.desc Λ[n + 2, i.castSucc].ι q (SSet.yonedaEquiv.symm v.1) := ⟨by
    refine horn.hom_ext' fun j hj => ?_
    rw [horn.IsCompatible.ι_desc_assoc, horn.ι_ι_assoc]
    induction j using Fin.lastCases with
    | last =>
      rw [hlast, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.eq_symm_apply]
      refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
        ((congrArg (τ ≫ ·) Limits.pullback.condition).trans (Category.assoc _ _ _).symm))).trans ?_
      exact congrArg (fun θ : ⦋n + 1⦌ ⟶ ⦋n + 2⦌ => S.map θ.op v.1) (init_mk (n + 1))
    | cast j =>
      have hj' : j ≠ i := fun e => hj (congrArg _ e)
      rw [hcast j hj', yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, hface]
      refine congrArg SSet.yonedaEquiv.symm ?_
      exact congrArg Subtype.val
        (ConcreteCategory.congr_hom (NatTrans.congr_app hv _) (face j hj'))⟩
  have hlift : sq.HasLift := (mem_innerFibrations q _ (horn_ι_mem_innerHornInclusions
    (Fin.castSucc_pos hi) (Fin.castSucc_lt_last i))).sq_hasLift sq
  let w : O _⦋n + 2⦌ := SSet.yonedaEquiv sq.lift
  have hwj : ∀ (j : Fin (n + 3)) (hj : j ≠ i.castSucc), O.δ j w = SSet.yonedaEquiv (f j hj) := by
    intro j hj
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι _ _ hj, Category.assoc, sq.fac_left,
      hf.ι_desc]
  have hw : O.map (atLast ⦋n + 1⦌).op w = z := by
    have h₀ : (0 : Fin (n + 2)) ≠ i := (ne_of_gt hi).symm
    have e := hwj (0 : Fin (n + 2)).castSucc (Fin.castSucc_injective _ |>.ne h₀)
    rw [hcast 0 h₀, Equiv.apply_symm_apply] at e
    refine Eq.trans ?_ (κ.app _ (face 0 h₀)).2
    rw [← e]
    change _ = O.map _ (O.map (SimplexCategory.δ (Fin.castSucc 0)).op w)
    rw [← Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun θ : ⦋0⦌ ⟶ ⦋n + 2⦌ => O.map θ.op w) ?_
    rw [← snoc_δ]
    exact (atLast_comp_snoc (SimplexCategory.δ (0 : Fin (n + 2)))).symm
  let W : (slice z) _⦋n + 1⦌ := ⟨w, hw⟩
  refine ⟨SSet.yonedaEquiv.symm W, ?_, ?_⟩
  · refine horn.hom_ext' fun j hj => ?_
    rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_eq]
    refine Subtype.ext ?_
    have e := hwj j.castSucc (Fin.castSucc_injective _ |>.ne hj)
    rw [hcast j hj, Equiv.apply_symm_apply] at e
    refine Eq.trans ?_ e
    exact congrArg (fun θ : ⦋n + 1⦌ ⟶ ⦋n + 2⦌ => O.map θ.op w) (snoc_δ j)
  · refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, toBase, Limits.pullback.lift_fst, yonedaEquiv_symm_comp,
        Equiv.symm_apply_eq]
      have e := hwj (Fin.last (n + 2)) (Fin.castSucc_lt_last i).ne'
      rw [hlast] at e
      refine Eq.trans ?_ e
      exact congrArg (fun θ : ⦋n + 1⦌ ⟶ ⦋n + 2⦌ => O.map θ.op w) (init_mk (n + 1))
    · rw [Category.assoc, toBase, Limits.pullback.lift_snd, yonedaEquiv_symm_comp,
        Equiv.symm_apply_eq]
      refine Subtype.ext ?_
      exact (Equiv.eq_symm_apply _).1 sq.fac_right

end ComplementaryLemmas.InducedTuple
