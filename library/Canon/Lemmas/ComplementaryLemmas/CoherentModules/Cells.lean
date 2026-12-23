import Canon.Lemmas.ComplementaryLemmas.CoherentModules.FamilySegal
import Canon.Lemmas.ComplementaryLemmas.CoherentModules.OperationUnit
import Canon.Lemmas.InfinityCat.Operators.ProductHomotopy

/-!
# Segal's condition for the homotopy category of a monoidal infinity-category

For a monoidal infinity-category `p : A ⟶ N(Δᵒᵖ)` an object of the homotopy category of `A` over
`[n]` is the same as a family of `n` objects over `[1]`, its members, and an arrow into it is a
family of arrows into the members.  So objects over `[n + 1]` are pairs of an object over `[n]` and
one over `[1]`.

## Main results

* `ComplementaryLemmas.CoherentModules.exists_cells`, `ComplementaryLemmas.CoherentModules.existsUnique_cells`:
  families.
* `ComplementaryLemmas.CoherentModules.hasPairs_self`: pairs.
* `ComplementaryLemmas.CoherentModules.hasEmpty`: the empty family.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.HomotopyAction Simplicial SSet Limits Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.MapEdge (component)

namespace ComplementaryLemmas

namespace CoherentModules

/-- The inclusion of a cell, as a map of ordinals. -/
theorem ordHom_eq_cellHom {n : ℕ} {θ : Fin (1 + 1) → Fin (n + 1)} (h : Monotone θ) {i : Fin n}
    (h₀ : θ 0 = i.castSucc) (h₁ : θ 1 = i.succ) :
    ordHom.{u} ⟨θ, h⟩ = (DeltaN.cellHom.{u} (fun _ : Fin 1 => ⦋n⦌) fun _ => i).op := by
  refine congrArg (fun f : (⦋1⦌ : SimplexCategory) ⟶ ⦋n⦌ => Quiver.Hom.op
    (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of fun _ => ⦋n⦌ from fun _ => f))
    (a₁ := SimplexCategory.mkHom ⟨θ, h⟩) (a₂ := SimplexCategory.mkOfSucc i) ?_
  ext k : 3
  fin_cases k
  · exact h₀
  · exact h₁

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1} (hp : IsDeltaMonoidal 1 p)
include hp

/-- Segal's condition: the homotopy category of the fibre over `[n]`, and the functors that give the
members of a family. -/
theorem exists_segal_cells (n : ℕ) :
    ∃ (G : ∀ _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n⦌), ((truncation 2).obj
        (fibre p (NDelta.pt fun _ => ⦋n⦌) : SSet.{u})).HomotopyCategory ⥤
          (baseFunctor p).Fiber (ordinal 1))
      (τ : ∀ c, baseFibreHo p n ⋙ Functor.Fiber.fiberInclusion ⟶
        G c ⋙ Functor.Fiber.fiberInclusion),
      (∀ c y, (baseFunctor p).IsStronglyCocartesian
        (a := Functor.Fiber.fiberInclusion.obj ((baseFibreHo p n).obj y))
        (b := Functor.Fiber.fiberInclusion.obj ((G c).obj y))
        (DeltaN.cellHom.{u} (fun _ : Fin 1 => ⦋n⦌) c).op ((τ c).app y)) ∧
      (∀ (y y' : _) (g : ∀ c, (G c).obj y ⟶ (G c).obj y'), ∃! h : y ⟶ y', ∀ c, (G c).map h = g c) ∧
      ∀ x : ∀ _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n⦌), (baseFunctor p).Fiber (ordinal 1),
        ∃ y, ∀ c, Nonempty ((G c).obj y ≅ x c) := by
  have hAq := hp.isCoCartesianFibration.quasicategory_nDelta
  have : InnerFibration p := hp.isCoCartesianFibration.1
  obtain ⟨F, hF, hE⟩ := hp.segal fun _ => ⦋n⦌
  have : Quasicategory (fibre p (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) := quasicategory_fibre p _
  have : Quasicategory (fibre p (NDelta.corolla 1) : SSet.{u}) := quasicategory_fibre p _
  choose H hH H₀ H₁ using hF
  let J := fibreToFiber (D := (DeltaN.{u} 1)ᵒᵖ) p (NDelta.corolla 1)
  have hJ : J.IsEquivalence :=
    have : InnerFibration (show A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from p) := hp.isCoCartesianFibration.1
    isEquivalence_fibreToFiber (D := (DeltaN.{u} 1)ᵒᵖ) p _
  let G := fun c => mapHomotopyCategory ((truncation 2).map (F c)) ⋙ J
  let τ : ∀ c, baseFibreHo p n ⋙ Functor.Fiber.fiberInclusion ⟶
      G c ⋙ Functor.Fiber.fiberInclusion := fun c =>
    homotopyNatTrans (H c) (H₀ c) (H₁ c) ≫ eqToHom (toBaseHo_comp (F c) (fibre p _).ι)
  have hτ : ∀ c k, (τ c).app (HomotopyCategory.mk k) =
      HomotopyCategory.homMk (component (H c) (H₀ c) (H₁ c) k).toTruncated := fun c k =>
    (congrArg (_ ≫ ·) (eqToHom_app _ _)).trans (Category.comp_id _)
  have hov : ∀ c (k : (fibre p (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) _⦋0⦌),
      p.app _ (component (H c) (H₀ c) (H₁ c) k).edge = (NDelta.cellEdge _ c).edge := fun c k =>
    (SSet.yonedaEquiv_comp _ _).symm.trans
      (by rw [Category.assoc, (hH c).1]; exact component_snd_yonedaEquiv_symm _ k)
  refine ⟨G, τ, fun c y => ?_, fun y y' g => ?_, fun x => ?_⟩
  · obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective y
    rw [hτ]
    exact IsCoCartesianEdge.isStronglyCocartesian_homMk
      (p := (show A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from p)) (e := component (H c) (H₀ c) (H₁ c) k)
      ((hH c).2 k) _ (hov c k)
  · obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective y
    obtain ⟨k', rfl⟩ := HomotopyCategory.mk_surjective y'
    have hg : ∀ c, ∃ e : Edge ((F c).app _ k) ((F c).app _ k'),
        J.map (HomotopyCategory.homMk e.toTruncated) = g c := fun c => by
      obtain ⟨m, hm⟩ := J.map_surjective (g c)
      obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (x := (F c).app _ k) (y := (F c).app _ k') m
      exact ⟨e, hm⟩
    choose e he using hg
    obtain ⟨E, hE'⟩ := Operators.exists_edge_family_of_isEquivalence hE e
    refine ⟨HomotopyCategory.homMk E.toTruncated, fun c => ?_, fun m hm => ?_⟩
    · exact (congrArg J.map (hE' c)).trans (he c)
    · obtain ⟨E', rfl⟩ := TwoCells.exists_homMk_eq m
      refine Operators.homMk_eq_of_isEquivalence hE fun c => ?_
      exact J.map_injective ((hm c).trans ((he c).symm.trans (congrArg J.map (hE' c).symm)))
  · have hx : ∀ c, ∃ z, Nonempty (J.obj (HomotopyCategory.mk z) ≅ x c) := fun c => by
      obtain ⟨z, hz⟩ := HomotopyCategory.mk_surjective (J.objPreimage (x c))
      exact ⟨z, ⟨eqToIso (congrArg J.obj hz) ≪≫ J.objObjPreimageIso (x c)⟩⟩
    choose z hz using hx
    obtain ⟨y, hy⟩ := Operators.exists_lift_family_of_isEquivalence hE z
    refine ⟨HomotopyCategory.mk y, fun c => ?_⟩
    obtain ⟨e, he⟩ := hy c
    exact ⟨J.mapIso (@asIso _ _ _ _ (HomotopyCategory.homMk e.toTruncated) he) ≪≫ (hz c).some⟩

omit hp in
/-- A pair of values as a monotone map. -/
theorem monotone_pair {α : Type*} [Preorder α] {a b : α} (h : a ≤ b) : Monotone ![a, b] :=
  fun k l hkl => match k, l, hkl with
    | 0, 0, _ => le_rfl
    | 0, 1, _ => h
    | 1, 1, _ => le_rfl

omit hp in
/-- A cocartesian arrow over the inclusion of a cell. -/
theorem isCoOver_cell_iff {𝒵 : Type*} [Category 𝒵] {Q : 𝒵 ⥤ (DeltaN.{u} 1)ᵒᵖ} {x y : 𝒵}
    {φ : x ⟶ y} {n : ℕ} (i : Fin n) :
    IsCoOver Q ![i.castSucc, i.succ] φ ↔ Q.IsStronglyCocartesian
      (DeltaN.cellHom.{u} (fun _ : Fin 1 => ⦋n⦌) fun _ => i).op φ := by
  have h : Monotone ![i.castSucc, i.succ] := monotone_pair i.castSucc_lt_succ.le
  rw [← ordHom_eq_cellHom h rfl rfl]
  exact ⟨fun h => h.2, fun h' => ⟨h, h'⟩⟩

/-- Every family of objects is the family of members of an object over `[n]`. -/
theorem exists_cells {n : ℕ} (a : Fin n → ((truncation 2).obj A).HomotopyCategory)
    (ha : ∀ i, (baseFunctor p).obj (a i) = ordinal 1) :
    ∃ (v : ((truncation 2).obj A).HomotopyCategory) (κ : ∀ i, v ⟶ a i),
      (baseFunctor p).obj v = ordinal n ∧
        ∀ i, IsCoOver (baseFunctor p) ![i.castSucc, i.succ] (κ i) := by
  obtain ⟨G, τ, hτ, -, hx⟩ := exists_segal_cells hp n
  obtain ⟨v, η, hv, hη⟩ := exists_family_of_surjective
    (fun c => (DeltaN.cellHom.{u} (fun _ : Fin 1 => ⦋n⦌) c).op) (baseFibreHo p n) G τ hτ
    (fun c => a (c 0)) (fun c => ha (c 0)) (hx _)
  exact ⟨v, fun i => η fun _ => i, hv, fun i => (isCoOver_cell_iff i).2 (hη _)⟩

/-- An arrow into an object over `[n]` is a family of arrows into its members. -/
theorem existsUnique_cells {n : ℕ} {v : ((truncation 2).obj A).HomotopyCategory}
    {a : Fin n → ((truncation 2).obj A).HomotopyCategory} (hv : (baseFunctor p).obj v = ordinal n)
    {κ : ∀ i, v ⟶ a i} (hκ : ∀ i, IsCoOver (baseFunctor p) ![i.castSucc, i.succ] (κ i)) {b : ℕ}
    {θ : Fin (n + 1) → Fin (b + 1)} (hθ : Monotone θ)
    {U : ((truncation 2).obj A).HomotopyCategory} (hU : (baseFunctor p).obj U = ordinal b)
    (g : ∀ i, U ⟶ a i) (hg : ∀ i, IsOver (baseFunctor p) ![θ i.castSucc, θ i.succ] (g i)) :
    ∃! k : U ⟶ v, IsOver (baseFunctor p) θ k ∧ ∀ i, k ≫ κ i = g i := by
  have hAq := hp.isCoCartesianFibration.quasicategory_nDelta
  obtain ⟨G, τ, hτ, hG, -⟩ := exists_segal_cells hp n
  have : (baseFibreHo p n).IsEquivalence :=
    have : InnerFibration (show A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from p) := hp.isCoCartesianFibration.1
    isEquivalence_fibreToFiber (D := (DeltaN.{u} 1)ᵒᵖ) p _
  have hc : ∀ c : DeltaN.Cell (fun _ : Fin 1 => ⦋n⦌), (fun _ => c 0) = c := fun c => by
    funext k
    obtain rfl := Subsingleton.elim k 0
    rfl
  obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := existsUnique_family_lift
    (fun c => (DeltaN.cellHom.{u} (fun _ : Fin 1 => ⦋n⦌) c).op) (baseFibreHo p n) G τ hτ hG
    (fun x _ f => IsCoCartesianFibration.exists_isStronglyCocartesian
      (p := (show A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from p)) hp.isCoCartesianFibration x f) hv
    (x := fun c => a (c 0)) (fun c => κ (c 0)) (fun c => by
      have := (isCoOver_cell_iff (c 0)).1 (hκ (c 0))
      rwa [hc c] at this) hU (ordHom ⟨θ, hθ⟩) (fun c => g (c 0)) (fun c => by
      have h : Monotone ![(c 0).castSucc, (c 0).succ] := monotone_pair (c 0).castSucc_lt_succ.le
      have e := ordHom_eq_cellHom.{u} h rfl rfl
      rw [hc c] at e
      rw [← e]
      exact ((hg (c 0)).congr (θ₁ := θ ∘ ![(c 0).castSucc, (c 0).succ])
        (by intro i; fin_cases i <;> rfl)).2)
  exact ⟨k, ⟨⟨hθ, hk⟩, fun i => hk' fun _ => i⟩, fun k' h => hu k' ⟨h.1.2, fun c => h.2 (c 0)⟩⟩

omit hp in
/-- Every object of the simplex category is an ordinal. -/
theorem exists_eq_ordinal (d : (DeltaN.{u} 1)ᵒᵖ) : ∃ n, d = ordinal n :=
  ⟨(d.unop.shape 0).len, congrArg op (ULift.ext _ _ (funext fun k => by
    obtain rfl := Subsingleton.elim k 0
    rfl))⟩

omit hp in
/-- Every arrow lies over some map of ordinals. -/
theorem exists_isOver {𝒵 : Type*} [Category 𝒵] {Q : 𝒵 ⥤ (DeltaN.{u} 1)ᵒᵖ} {x y : 𝒵} {a b : ℕ}
    (hx : Q.obj x = ordinal b) (hy : Q.obj y = ordinal a) (φ : x ⟶ y) :
    ∃ θ : Fin (a + 1) → Fin (b + 1), IsOver Q θ φ := by
  let f : ordinal.{u} b ⟶ ordinal a := eqToHom hx.symm ≫ Q.map φ ≫ eqToHom hy
  have hf : Q.IsHomLift f φ := inferInstance
  have e : f = ordHom (f.unop 0).toOrderHom := Quiver.Hom.unop_inj (funext fun k => by
    obtain rfl := Subsingleton.elim k 0
    rfl)
  exact ⟨(f.unop 0).toOrderHom, (f.unop 0).toOrderHom.monotone, by rwa [e] at hf⟩

omit hp in
/-- An arrow lies over only one map of ordinals. -/
theorem IsOver.unique {𝒵 : Type*} [Category 𝒵] {Q : 𝒵 ⥤ (DeltaN.{u} 1)ᵒᵖ} {x y : 𝒵} {a b : ℕ}
    {θ θ' : Fin (a + 1) → Fin (b + 1)} {φ : x ⟶ y} (h : IsOver Q θ φ) (h' : IsOver Q θ' φ) :
    θ = θ' := by
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := h'
  have e : ordHom.{u} ⟨θ, m⟩ = ordHom ⟨θ', m'⟩ :=
    (IsHomLift.fac Q (ordHom ⟨θ, m⟩) φ).trans (IsHomLift.fac Q (ordHom ⟨θ', m'⟩) φ).symm
  exact congrArg (fun f : ordinal.{u} b ⟶ ordinal a => ⇑(f.unop 0).toOrderHom) e

/-- Cocartesian lifts exist. -/
theorem exists_isCoOver {a b : ℕ} {x : ((truncation 2).obj A).HomotopyCategory}
    (hx : (baseFunctor p).obj x = ordinal b) {θ : Fin (a + 1) → Fin (b + 1)} (hθ : Monotone θ) :
    ∃ (y : _) (φ : x ⟶ y), IsCoOver (baseFunctor p) θ φ := by
  have hAq := hp.isCoCartesianFibration.quasicategory_nDelta
  obtain ⟨y, φ, hφ⟩ := IsCoCartesianFibration.exists_isStronglyCocartesian
    (p := (show A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from p)) hp.isCoCartesianFibration x
    (eqToHom hx ≫ ordHom ⟨θ, hθ⟩)
  refine ⟨y, φ, hθ, ?_⟩
  have key : ∀ {d : (DeltaN.{u} 1)ᵒᵖ} (h : d = ordinal b),
      (baseFunctor p).IsStronglyCocartesian (eqToHom h ≫ ordHom ⟨θ, hθ⟩) φ →
        (baseFunctor p).IsStronglyCocartesian (ordHom ⟨θ, hθ⟩) φ := by
    rintro _ rfl h
    simpa using h
  exact key hx hφ

/-- Segal's condition for the empty family. -/
theorem hasEmpty : HasEmpty (baseFunctor p) where
  exists_hom := fun {n V z} hV hz i => by
    have hi : Monotone (![i] : Fin 1 → Fin (n + 1)) := fun k l _ =>
      (congrArg _ (Subsingleton.elim k l)).le
    obtain ⟨z', φ, hφ⟩ := exists_isCoOver hp hV hi
    have hz' := hφ.isOver.target
    obtain ⟨χ, ⟨hχ, -⟩, -⟩ := existsUnique_cells hp hz (a := fun i => i.elim0)
      (κ := fun i => i.elim0) (fun i => i.elim0) monotone_id hz' (fun i => i.elim0)
      (fun i => i.elim0)
    obtain ⟨χ', ⟨hχ', -⟩, -⟩ := existsUnique_cells hp hz' (a := fun i => i.elim0)
      (κ := fun i => i.elim0) (fun i => i.elim0) monotone_id hz (fun i => i.elim0)
      (fun i => i.elim0)
    have key : ∀ {y : ((truncation 2).obj A).HomotopyCategory} {k : y ⟶ y},
        (baseFunctor p).obj y = ordinal 0 → IsOver (baseFunctor p) (id : Fin 1 → Fin 1) k →
          k = 𝟙 y := fun {y k} hy hk =>
      (existsUnique_cells hp hy (a := fun i => i.elim0) (κ := fun i => i.elim0)
        (fun i => i.elim0) monotone_id hy (fun i => i.elim0) (fun i => i.elim0)).unique
        ⟨hk, fun i => i.elim0⟩ ⟨isOver_id hy, fun i => i.elim0⟩
    have : IsIso χ := ⟨χ', key hz' (hχ.comp hχ' fun _ => rfl), key hz (hχ'.comp hχ fun _ => rfl)⟩
    exact ⟨φ ≫ χ, hφ.comp hχ.isCoOver fun _ => rfl⟩
  hom_ext := fun {n V z i k k'} hk hk' =>
    (existsUnique_cells hp hk.target (a := fun i => i.elim0) (κ := fun i => i.elim0)
      (fun i => i.elim0) hk.1 hk.source (fun i => i.elim0) (fun i => i.elim0)).unique
      ⟨hk, fun i => i.elim0⟩ ⟨hk', fun i => i.elim0⟩

/-- An arrow is cocartesian if its components are. -/
theorem isCoOver_cells {n b : ℕ} {v U : ((truncation 2).obj A).HomotopyCategory}
    {a : Fin n → ((truncation 2).obj A).HomotopyCategory} {κ : ∀ i, v ⟶ a i}
    (hκ : ∀ i, IsCoOver (baseFunctor p) ![i.castSucc, i.succ] (κ i))
    {θ : Fin (n + 1) → Fin (b + 1)} {k : U ⟶ v} (hk : IsOver (baseFunctor p) θ k)
    (h : ∀ i, IsCoOver (baseFunctor p) ![θ i.castSucc, θ i.succ] (k ≫ κ i)) :
    IsCoOver (baseFunctor p) θ k := by
  obtain ⟨v', φ, hφ⟩ := exists_isCoOver hp hk.source hk.1
  obtain ⟨χ, hχ, rfl⟩ := hφ.exists_fac hk monotone_id fun _ => rfl
  have hχκ : ∀ i, IsCoOver (baseFunctor p) ![i.castSucc, i.succ] (χ ≫ κ i) := fun i => by
    have := h i
    rw [Category.assoc] at this
    exact hφ.of_comp this (hχ.comp (hκ i).isOver fun _ => rfl) (by intro k; fin_cases k <;> rfl)
  obtain ⟨ψ, ⟨hψ, e⟩, -⟩ := existsUnique_cells hp hφ.isOver.target hχκ monotone_id hk.target κ
    fun i => (hκ i).isOver
  have e₁ : χ ≫ ψ = 𝟙 v' :=
    (existsUnique_cells hp hφ.isOver.target hχκ monotone_id hφ.isOver.target (fun i => χ ≫ κ i)
      fun i => (hχκ i).isOver).unique ⟨hχ.comp hψ fun _ => rfl, fun i => by
        rw [Category.assoc, e]⟩ ⟨isOver_id hφ.isOver.target, fun _ => Category.id_comp _⟩
  have e₂ : ψ ≫ χ = 𝟙 v :=
    (existsUnique_cells hp hk.target hκ monotone_id hk.target κ
      fun i => (hκ i).isOver).unique ⟨hψ.comp hχ fun _ => rfl, fun i => by
        rw [Category.assoc, e]⟩ ⟨isOver_id hk.target, fun _ => Category.id_comp _⟩
  have : IsIso χ := ⟨ψ, e₁, e₂⟩
  exact hφ.comp hχ.isCoOver fun _ => rfl

section Pairs

variable {n : ℕ} {V w c : ((truncation 2).obj A).HomotopyCategory}

/-- The members of an object that is a pair of an object over `[n]` and one over `[1]`. -/
theorem exists_pair_cells (hw : (baseFunctor p).obj w = ordinal n) :
    ∃ (a : Fin (n + 1) → ((truncation 2).obj A).HomotopyCategory)
      (κ : ∀ i : Fin n, w ⟶ a i.castSucc),
      a (Fin.last n) = c ∧ ∀ i, IsCoOver (baseFunctor p) ![i.castSucc, i.succ] (κ i) := by
  have h := fun i : Fin n => exists_isCoOver hp hw (monotone_pair i.castSucc_lt_succ.le)
  choose w' κ hκ using h
  obtain ⟨a, rfl, ha⟩ : ∃ a : Fin (n + 1) → ((truncation 2).obj A).HomotopyCategory,
      (fun i : Fin n => a i.castSucc) = w' ∧ a (Fin.last n) = c :=
    ⟨Fin.snoc w' c, funext fun i => Fin.snoc_castSucc (α := fun _ => _) _ _ _,
      Fin.snoc_last (α := fun _ => _) _ _⟩
  exact ⟨a, κ, ha, hκ⟩

variable {l : V ⟶ w} {ρ : V ⟶ c}
  (hl : IsCoOver (baseFunctor p) (Fin.castSucc : Fin (n + 1) → Fin (n + 1 + 1)) l)
  (hρ : IsCoOver (baseFunctor p) ![(Fin.last n).castSucc, (Fin.last n).succ] ρ)
include hl hρ

/-- Arrows into a pair. -/
theorem existsUnique_pair {b : ℕ} {θ : Fin (n + 1 + 1) → Fin (b + 1)} (hθ : Monotone θ)
    {U : ((truncation 2).obj A).HomotopyCategory} {f : U ⟶ w} {g : U ⟶ c}
    (hf : IsOver (baseFunctor p) (fun i : Fin (n + 1) => θ i.castSucc) f)
    (hg : IsOver (baseFunctor p) ![θ (Fin.last n).castSucc, θ (Fin.last n).succ] g) :
    ∃! k : U ⟶ V, IsOver (baseFunctor p) θ k ∧ k ≫ l = f ∧ k ≫ ρ = g := by
  have hw := hl.isOver.target
  obtain ⟨a, κ, rfl, hκ⟩ := exists_pair_cells hp (c := c) hw
  let κ' : ∀ i, V ⟶ a i := Fin.lastCases ρ fun i => l ≫ κ i
  let g' : ∀ i, U ⟶ a i := Fin.lastCases g fun i => f ≫ κ i
  have e₁ : κ' (Fin.last n) = ρ := Fin.lastCases_last
  have e₂ : ∀ i : Fin n, κ' i.castSucc = l ≫ κ i := fun i => Fin.lastCases_castSucc i
  have e₃ : g' (Fin.last n) = g := Fin.lastCases_last
  have e₄ : ∀ i : Fin n, g' i.castSucc = f ≫ κ i := fun i => Fin.lastCases_castSucc i
  have hκ' : ∀ i, IsCoOver (baseFunctor p) ![i.castSucc, i.succ] (κ' i) := fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rwa [e₁]
    · rw [e₂]
      exact hl.comp (hκ i) (by intro k; fin_cases k <;> rfl)
  obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := existsUnique_cells hp hl.isOver.source hκ' hθ hf.source g'
    (fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rwa [e₃]
      · rw [e₄]
        exact hf.comp (hκ i).isOver (by intro k; fin_cases k <;> rfl))
  have hkl : k ≫ l = f := by
    refine (existsUnique_cells hp hw hκ hf.1 hf.source (fun i => f ≫ κ i) fun i =>
      hf.comp (hκ i).isOver (by intro k; fin_cases k <;> rfl)).unique
        ⟨hk.comp hl.isOver fun _ => rfl, fun i => ?_⟩ ⟨hf, fun _ => rfl⟩
    rw [Category.assoc, ← e₂, hk', e₄]
  refine ⟨k, ⟨hk, hkl, ?_⟩, fun k' ⟨h₁, h₂, h₃⟩ => hu k' ⟨h₁, fun i => ?_⟩⟩
  · rw [← e₁, hk', e₃]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [e₁, e₃, h₃]
    · rw [e₂, e₄, ← Category.assoc, h₂]

/-- Arrows into a pair are determined by their components. -/
theorem pair_hom_ext {U : ((truncation 2).obj A).HomotopyCategory} {k k' : U ⟶ V}
    (e₁ : k ≫ l = k' ≫ l) (e₂ : k ≫ ρ = k' ≫ ρ) : k = k' := by
  obtain ⟨b, hU⟩ := exists_eq_ordinal ((baseFunctor p).obj U)
  obtain ⟨θ, hθ⟩ := exists_isOver hU hl.isOver.source k
  obtain ⟨θ', hθ'⟩ := exists_isOver hU hl.isOver.source k'
  have h₁ := hθ.comp hl.isOver fun _ => rfl
  have h₂ := hθ'.comp hl.isOver fun _ => rfl
  have h₃ := hθ.comp (θ'' := ![θ (Fin.last n).castSucc, θ (Fin.last n).succ]) hρ.isOver
    (by intro k; fin_cases k <;> rfl)
  have h₄ := hθ'.comp (θ'' := ![θ' (Fin.last n).castSucc, θ' (Fin.last n).succ]) hρ.isOver
    (by intro k; fin_cases k <;> rfl)
  obtain rfl : θ = θ' := by
    rw [e₁] at h₁
    rw [e₂] at h₃
    funext i
    refine Fin.lastCases ?_ (fun i => congrFun (h₁.unique h₂) i) i
    exact congrFun (h₃.unique h₄) 1
  exact (existsUnique_pair hp hl hρ hθ.1 h₁ h₃).unique ⟨hθ, rfl, rfl⟩ ⟨hθ', e₁.symm, e₂.symm⟩

/-- An arrow into a pair is cocartesian if its components are. -/
theorem isCoOver_pair {b : ℕ} {θ : Fin (n + 1 + 1) → Fin (b + 1)}
    {U : ((truncation 2).obj A).HomotopyCategory} {k : U ⟶ V} (hk : IsOver (baseFunctor p) θ k)
    (h₁ : IsCoOver (baseFunctor p) (fun i : Fin (n + 1) => θ i.castSucc) (k ≫ l))
    (h₂ : IsCoOver (baseFunctor p) ![θ (Fin.last n).castSucc, θ (Fin.last n).succ] (k ≫ ρ)) :
    IsCoOver (baseFunctor p) θ k := by
  obtain ⟨V', φ, hφ⟩ := exists_isCoOver hp hk.source hk.1
  obtain ⟨χ, hχ, rfl⟩ := hφ.exists_fac hk monotone_id fun _ => rfl
  rw [Category.assoc] at h₁ h₂
  have hl' := hφ.of_comp h₁ (hχ.comp (θ'' := Fin.castSucc) hl.isOver fun _ => rfl) fun _ => rfl
  have hρ' := hφ.of_comp h₂ (hχ.comp (θ'' := ![(Fin.last n).castSucc, (Fin.last n).succ]) hρ.isOver
    fun _ => rfl) (by intro k; fin_cases k <;> rfl)
  obtain ⟨ψ, ⟨hψ, e₁, e₂⟩, -⟩ := existsUnique_pair hp hl' hρ' monotone_id hl.isOver hρ.isOver
  have : IsIso χ := ⟨ψ, pair_hom_ext hp hl' hρ' (by simp [e₁]) (by simp [e₂]),
    pair_hom_ext hp hl hρ (by simpa using e₁) (by simpa using e₂)⟩
  exact hφ.comp hχ.isCoOver fun _ => rfl

end Pairs

/-- In a monoidal infinity-category the pairs of Segal's condition exist. -/
theorem hasPairs_self : HasPairs (baseFunctor p) (𝟭 _) 1 where
  exists_pair := fun {n} w c hw hc => by
    have H : ∀ N : ℕ, N = n + 1 → ∀ (h₁ : ∀ i : Fin (n + 1), (i : ℕ) < N + 1)
        (h₂ : ∀ i : Fin 2, n + i < N + 1), ∃ (V : _) (l : V ⟶ w) (ρ : V ⟶ c),
          IsCoOver (baseFunctor p) (fun i => (⟨i, h₁ i⟩ : Fin (N + 1))) l ∧
            IsCoOver (baseFunctor p) (fun i : Fin (1 + 1) => (⟨n + i, h₂ i⟩ : Fin (N + 1))) ρ := by
      rintro _ rfl h₁ h₂
      obtain ⟨a, κ, rfl, hκ⟩ := exists_pair_cells hp (c := c) hw
      obtain ⟨V, κ', hV, hκ'⟩ := exists_cells hp a fun i => by
        refine Fin.lastCases hc (fun i => (hκ i).isOver.target) i
      obtain ⟨l, ⟨hl, hl'⟩, -⟩ := existsUnique_cells hp hw hκ Fin.strictMono_castSucc.monotone hV
        (fun i => κ' i.castSucc) fun i => (hκ' i.castSucc).isOver
      refine ⟨V, l, κ' (Fin.last n), ?_, (hκ' (Fin.last n)).congr
        (by intro k; fin_cases k <;> rfl)⟩
      exact isCoOver_cells hp hκ hl fun i => by
        rw [hl']
        exact hκ' i.castSucc
    exact H _ (Nat.add_comm 1 n) _ _
  exists_lift := fun {n b V c w l ρ} hl hρ θ hθ U f g hf hg => by
    have H : ∀ N : ℕ, N = n + 1 → ∀ (h₁ : ∀ i : Fin (n + 1), (i : ℕ) < N + 1)
        (h₂ : ∀ i : Fin 2, n + i < N + 1) (θ : Fin (N + 1) → Fin (b + 1)), Monotone θ →
          IsCoOver (baseFunctor p) (fun i => (⟨i, h₁ i⟩ : Fin (N + 1))) l →
          IsCoOver (baseFunctor p) (fun i : Fin (1 + 1) => (⟨n + i, h₂ i⟩ : Fin (N + 1))) ρ →
          IsOver (baseFunctor p) (fun i => θ (⟨i, h₁ i⟩ : Fin (N + 1))) f →
          IsOver (baseFunctor p) (fun i : Fin (1 + 1) => θ (⟨n + i, h₂ i⟩ : Fin (N + 1))) g →
          ∃ k : U ⟶ V, IsOver (baseFunctor p) θ k ∧ k ≫ l = f ∧ k ≫ ρ = g := by
      rintro _ rfl h₁ h₂ θ hθ hl hρ hf hg
      exact (existsUnique_pair hp hl (hρ.congr (by intro k; fin_cases k <;> rfl)) hθ hf
        (hg.congr (by intro k; fin_cases k <;> rfl))).exists
    exact H _ (Nat.add_comm 1 n) _ _ θ hθ hl hρ hf hg
  hom_ext := fun {n V c w l ρ} hl hρ U k k' e₁ e₂ => by
    have H : ∀ N : ℕ, N = n + 1 → ∀ (h₁ : ∀ i : Fin (n + 1), (i : ℕ) < N + 1)
        (h₂ : ∀ i : Fin 2, n + i < N + 1),
          IsCoOver (baseFunctor p) (fun i => (⟨i, h₁ i⟩ : Fin (N + 1))) l →
          IsCoOver (baseFunctor p) (fun i : Fin (1 + 1) => (⟨n + i, h₂ i⟩ : Fin (N + 1))) ρ →
          k = k' := by
      rintro _ rfl h₁ h₂ hl hρ
      exact pair_hom_ext hp hl (hρ.congr (by intro k; fin_cases k <;> rfl)) e₁ e₂
    exact H _ (Nat.add_comm 1 n) _ _ hl hρ
  isCoOver := fun {n b V c w l ρ} hl hρ θ U k hk h₃ h₄ => by
    have H : ∀ N : ℕ, N = n + 1 → ∀ (h₁ : ∀ i : Fin (n + 1), (i : ℕ) < N + 1)
        (h₂ : ∀ i : Fin 2, n + i < N + 1) (θ : Fin (N + 1) → Fin (b + 1)),
          IsCoOver (baseFunctor p) (fun i => (⟨i, h₁ i⟩ : Fin (N + 1))) l →
          IsCoOver (baseFunctor p) (fun i : Fin (1 + 1) => (⟨n + i, h₂ i⟩ : Fin (N + 1))) ρ →
          IsOver (baseFunctor p) θ k →
          IsCoOver (baseFunctor p) (fun i => θ (⟨i, h₁ i⟩ : Fin (N + 1))) (k ≫ l) →
          IsCoOver (baseFunctor p) (fun i : Fin (1 + 1) => θ (⟨n + i, h₂ i⟩ : Fin (N + 1)))
            (k ≫ ρ) →
          IsCoOver (baseFunctor p) θ k := by
      rintro _ rfl h₁ h₂ θ hl hρ hk h₃ h₄
      exact isCoOver_pair hp hl (hρ.congr (by intro k; fin_cases k <;> rfl)) hk h₃
        (h₄.congr (by intro k; fin_cases k <;> rfl))
    exact H _ (Nat.add_comm 1 n) _ _ θ hl hρ hk h₃ h₄

end CoherentModules

end ComplementaryLemmas
