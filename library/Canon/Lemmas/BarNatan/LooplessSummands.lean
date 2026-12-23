/-
Smoothings without loops as direct summands.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.BarNatan.UniversalTrace

/-!
# Smoothings without loops as direct summands

Over a nonzero ring a smoothing `A` without loops is, up to a shift, a direct summand of a formal
direct sum of shifted smoothings exactly when one of these has the arcs of `A`, and the sum is
isomorphic to `A{s}` exactly when it consists of one smoothing without loops that has the arcs of
`A` and the shift `s`.

## Main results

* `BarNatan.ShiftedDotted.exists_iso_biprod_iff`: when `A` is a direct summand.
* `BarNatan.ShiftedDotted.nonempty_iso_embedding_iff`: when the sum is isomorphic to `A{s}`.
-/

open CategoryTheory Limits

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- Every summand of a formal direct sum splits off. -/
theorem CategoryTheory.Mat_.exists_iso_biprod {C : Type*} [Category* C] [Preadditive C]
    (M : Mat_ C) (x : M.ι) :
    ∃ D, Nonempty (M ≅ (Mat_.embedding C).obj (M.X x) ⊞ D) := by
  classical
  let D : Mat_ C := ⟨{y // y ≠ x}, fun y => M.X y⟩
  let i : ∀ y z : M.ι, M.X y ⟶ M.X z := (𝟙 M : Mat_.Hom M M)
  have hi (y z : M.ι) : ∑ w, i y w ≫ i w z = i y z :=
    congrFun (congrFun (Category.id_comp (𝟙 M)) y) z
  let inl : (Mat_.embedding C).obj (M.X x) ⟶ M := fun _ z => i x z
  let fst : M ⟶ (Mat_.embedding C).obj (M.X x) := fun y _ => i y x
  let inr : D ⟶ M := fun y z => i y z
  let snd : M ⟶ D := fun y z => i y z
  have h0 (y z : M.ι) (h : y ≠ z) : i y z = 0 := Mat_.id_apply_of_ne M y z h
  have h1 (y : M.ι) : i y y = 𝟙 _ := Mat_.id_apply_self M y
  let b : BinaryBicone ((Mat_.embedding C).obj (M.X x)) D :=
    { pt := M, fst := fst, snd := snd, inl := inl, inr := inr
      inl_fst := by
        funext u _
        exact (hi x x).trans ((h1 x).trans
          (Mat_.id_apply_self ((Mat_.embedding C).obj (M.X x)) u).symm)
      inl_snd := by
        funext _ z
        exact (hi x z).trans (h0 _ _ z.2.symm)
      inr_fst := by
        funext y _
        exact (hi y x).trans (h0 _ _ y.2)
      inr_snd := by
        funext y z
        refine (hi y z).trans ?_
        obtain rfl | h := eq_or_ne y z
        · exact (h1 y).trans (Mat_.id_apply_self D y).symm
        · exact (h0 _ _ fun e => h (Subtype.ext e)).trans (Mat_.id_apply_of_ne D y z h).symm }
  refine ⟨D, ⟨biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal b ?_)⟩⟩
  funext y z
  refine Eq.trans ?_ (hi y z)
  rw [Fintype.sum_eq_add_sum_subtype_ne _ x]
  change (∑ _ : PUnit, i y x ≫ i x z) + _ = _
  rw [Fintype.sum_unique]
  rfl

/-- The two inclusions and projections of a direct sum of two objects are orthogonal. -/
theorem CategoryTheory.Preadditive.comp_eq_zero_of_add_eq_id {C : Type*} [Category* C]
    [Preadditive C] {X Y Z : C} {p₁ : X ⟶ Y} {i₁ : Y ⟶ X} {p₂ : X ⟶ Z} {i₂ : Z ⟶ X}
    (e₁ : i₁ ≫ p₁ = 𝟙 Y) (e₂ : i₂ ≫ p₂ = 𝟙 Z) (h : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 X) : i₁ ≫ p₂ = 0 := by
  have h1 := congrArg (i₁ ≫ · ≫ p₂) h
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, e₂, Category.comp_id,
    Category.id_comp, reassoc_of% e₁] at h1
  exact left_eq_add.1 h1.symm

namespace BarNatan.ShiftedDotted

variable {k : ℕ} (R : Type) [CommRing R] {A : Smoothing k} [IsEmpty A.Loop] {s : ℤ}

/-- A smoothing without loops does not factor through a smoothing with other arcs. -/
theorem comp_eq_zero_of_pair_ne {X : ShiftedDotted R k} (h : X.smoothing.pair ≠ A.pair)
    (f : of R A s ⟶ X) (g : X ⟶ of R A s) : f ≫ g = 0 := by
  suffices H : ∀ O : Smoothing k, O.pair ≠ A.pair → ∀ (m : ℤ) (f : of R A s ⟶ of R O m)
      (g : of R O m ⟶ of R A s), f ≫ g = 0 from H X.smoothing h X.shift f g
  refine Smoothing.loop_induction (fun O hO h m f g => ?_) fun O O' hp hc ih h m f g => ?_
  · rcases le_total m s with hm | hm
    · rw [eq_zero_of_isEmpty R hm (fun _ => h) f, zero_comp]
    · rw [eq_zero_of_isEmpty R hm (fun _ => h.symm) g, comp_zero]
  · obtain ⟨p₁, i₁, p₂, i₂, -, -, e⟩ := exists_deloop R hp hc m
    have h' := ih (hp ▸ h)
    have h1 := h' _ (f ≫ p₁) (i₁ ≫ g)
    have h2 := h' _ (f ≫ p₂) (i₂ ≫ g)
    rw [← Category.id_comp g, ← e, Preadditive.add_comp, Preadditive.comp_add]
    simp only [Category.assoc] at h1 h2 ⊢
    rw [h1, h2, add_zero]

/-- A retract of a smoothing without loops is isomorphic to it. -/
theorem comp_eq_id_of_comp_eq_id {X : ShiftedDotted R k} {f : X ⟶ of R A s} {g : of R A s ⟶ X}
    (h : f ≫ g = 𝟙 X) : g ≫ f = 𝟙 _ := by
  obtain ⟨r, hr⟩ := (bijective_smul_id R A s).2 (g ≫ f)
  rw [LinearMap.toSpanSingleton_apply] at hr
  have h1 : r • 𝟙 X = 𝟙 X := by
    have h2 : f ≫ (g ≫ f) ≫ g = 𝟙 X := by rw [Category.assoc, reassoc_of% h, h]
    rw [← hr, Linear.smul_comp, Category.id_comp, Linear.comp_smul, h] at h2
    exact h2
  have h3 : (r - 1) • 𝟙 X = 0 := by rw [sub_smul, h1, one_smul, sub_self]
  rw [← hr, sub_eq_zero.1 (Cob3Dotl.eq_zero_of_smul_id_eq_zero R X.smoothing
    (congrArg (forget R k).map h3)), one_smul]

/-- Two retracts of a smoothing without loops are not orthogonal. -/
theorem comp_ne_zero_of_comp_eq_id [Nontrivial R] {X Y : ShiftedDotted R k} {f : X ⟶ of R A s}
    {g : of R A s ⟶ X} {f' : Y ⟶ of R A s} {g' : of R A s ⟶ Y} (h : f ≫ g = 𝟙 X)
    (h' : f' ≫ g' = 𝟙 Y) : f ≫ g' ≠ 0 := fun h0 =>
  id_shiftedDotted_ne_zero (of R A s) <| calc
    𝟙 _ = (g ≫ f) ≫ g' ≫ f' := by
      rw [comp_eq_id_of_comp_eq_id R h, comp_eq_id_of_comp_eq_id R h', Category.comp_id]
    _ = 0 := by rw [Category.assoc, reassoc_of% h0, zero_comp, comp_zero]

/-- A shifted smoothing is isomorphic to `A{s}` only when it has the arcs of `A`, no loops and the
shift `s`. -/
theorem pair_eq_of_iso [Nontrivial R] {O : Smoothing k} {m : ℤ} (e : of R O m ≅ of R A s) :
    O.pair = A.pair ∧ IsEmpty O.Loop ∧ m = s := by
  have h1 : 𝟙 (of R A s) ≠ 0 := id_shiftedDotted_ne_zero _
  have hp : O.pair = A.pair := by
    by_contra h
    exact h1 (e.inv_hom_id.symm.trans (comp_eq_zero_of_pair_ne R (X := of R O m) h e.inv e.hom))
  have hl : IsEmpty O.Loop := by
    rw [← Fintype.card_eq_zero_iff]
    by_contra hc
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hc
    let O₁ : Smoothing k := { O with
      Loop := Fin c, fintypeLoop := inferInstance, decEqLoop := inferInstance }
    obtain ⟨p₁, i₁, p₂, i₂, e₁, e₂, he⟩ := exists_deloop R (O := O₁) (O' := O) rfl
      (hc.trans (congrArg (· + 1) (Fintype.card_fin c).symm)) m
    have h0 := Preadditive.comp_eq_zero_of_add_eq_id e₁ e₂ he
    refine comp_ne_zero_of_comp_eq_id R (f := i₁ ≫ e.hom) (g := e.inv ≫ p₁) (f' := i₂ ≫ e.hom)
      (g' := e.inv ≫ p₂) ?_ ?_ ?_ <;> rwa [Category.assoc, e.hom_inv_id_assoc]
  refine ⟨hp, hl, ?_⟩
  by_contra hs
  refine h1 ?_
  rw [← e.inv_hom_id]
  rcases le_total m s with h | h
  · rw [eq_zero_of_isEmpty R h (fun h' => absurd h' hs) e.inv, zero_comp]
  · rw [eq_zero_of_isEmpty R h (fun h' => absurd h'.symm hs) e.hom, comp_zero]

/-- A formal direct sum of shifted smoothings is isomorphic to `A{s}`, for a smoothing `A` without
loops, exactly when it has one summand and this has the arcs of `A`, no loops and the shift `s`. -/
theorem nonempty_iso_embedding_iff [Nontrivial R] {M : Mat_ (ShiftedDotted R k)} :
    Nonempty (M ≅ (Mat_.embedding _).obj (of R A s)) ↔ ∃ x, (∀ y, y = x) ∧
      (M.X x).smoothing.pair = A.pair ∧ IsEmpty (M.X x).smoothing.Loop ∧ (M.X x).shift = s := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨x, hx, hp, hl, hs⟩ => ?_⟩
  · let f : ∀ x, M.X x ⟶ of R A s := fun x => e.hom x PUnit.unit
    let g : ∀ x, of R A s ⟶ M.X x := fun x => e.inv PUnit.unit x
    have hfg (x y : M.ι) : f x ≫ g y = (𝟙 M : Mat_.Hom M M) x y := by
      have h := congrFun (congrFun e.hom_inv_id x) y
      change ∑ _ : PUnit, f x ≫ g y = _ at h
      rwa [Fintype.sum_unique] at h
    have hid (x : M.ι) : f x ≫ g x = 𝟙 _ := (hfg x x).trans (Mat_.id_apply_self M x)
    have hM : Nonempty M.ι := by
      by_contra hM
      rw [not_nonempty_iff] at hM
      refine id_shiftedDotted_ne_zero (of R A s) ?_
      have h := congrFun (congrFun e.inv_hom_id PUnit.unit) PUnit.unit
      change ∑ x, g x ≫ f x = _ at h
      rw [Fintype.sum_empty] at h
      exact (h.trans (Mat_.id_apply_self ((Mat_.embedding _).obj (of R A s)) PUnit.unit)).symm
    obtain ⟨x⟩ := hM
    refine ⟨x, fun y => ?_, pair_eq_of_iso R
      ⟨f x, g x, hid x, comp_eq_id_of_comp_eq_id R (hid x)⟩⟩
    by_contra hy
    exact comp_ne_zero_of_comp_eq_id R (hid y) (hid x)
      ((hfg y x).trans (Mat_.id_apply_of_ne M y x hy))
  · let : Unique M.ι := ⟨⟨x⟩, hx⟩
    have hc : Fintype.card (M.X x).smoothing.Loop = Fintype.card A.Loop := by
      rw [Fintype.card_eq_zero, Fintype.card_eq_zero]
    let e : M.X x ≅ of R A s := isoOfIso R (Smoothing.Iso.ofCard (congrFun hp) hc) hs
    exact ⟨Mat_.isoBiproductEmbedding M ≪≫ biproductUniqueIso _ ≪≫ (Mat_.embedding _).mapIso e⟩

/-- A smoothing with the arcs of `A` and any loops has `A` as a direct summand, up to a shift. -/
theorem exists_iso_biprod_of_pair_eq {O : Smoothing k} (h : O.pair = A.pair) (m : ℤ) :
    ∃ s D, Nonempty ((Mat_.embedding _).obj (of R O m) ≅
      (Mat_.embedding _).obj (of R A s) ⊞ D) := by
  suffices H : ∀ O : Smoothing k, O.pair = A.pair → ∀ m, ∃ s D,
      Nonempty ((Mat_.embedding _).obj (of R O m) ≅ (Mat_.embedding _).obj (of R A s) ⊞ D) from
    H O h m
  refine Smoothing.loop_induction (fun O hO h m => ?_) fun O O' hp hc ih h m => ?_
  · obtain ⟨D, ⟨e⟩⟩ := Mat_.exists_iso_biprod ((Mat_.embedding _).obj (of R O m)) PUnit.unit
    have hl : Fintype.card O.Loop = Fintype.card A.Loop := by
      rw [Fintype.card_eq_zero, Fintype.card_eq_zero]
    exact ⟨m, D, ⟨e ≪≫ biprod.mapIso ((Mat_.embedding _).mapIso
      (isoOfIso R (Smoothing.Iso.ofCard (congrFun h) hl) rfl)) (Iso.refl D)⟩⟩
  · obtain ⟨p₁, i₁, p₂, i₂, e₁, e₂, he⟩ := exists_deloop R hp hc m
    obtain ⟨s, D, ⟨e⟩⟩ := ih (hp ▸ h) (m + 1)
    let J := Mat_.embedding (ShiftedDotted R k)
    let b : BinaryBicone (J.obj (of R O (m + 1))) (J.obj (of R O (m - 1))) :=
      { pt := J.obj (of R O' m), fst := J.map p₁, snd := J.map p₂, inl := J.map i₁, inr := J.map i₂
        inl_fst := by rw [← J.map_comp, e₁, J.map_id]
        inr_snd := by rw [← J.map_comp, e₂, J.map_id]
        inl_snd := by
          rw [← J.map_comp, Preadditive.comp_eq_zero_of_add_eq_id e₁ e₂ he, J.map_zero]
        inr_fst := by
          rw [← J.map_comp, Preadditive.comp_eq_zero_of_add_eq_id e₂ e₁ ((add_comm _ _).trans he),
            J.map_zero] }
    have hb : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt := by
      change J.map p₁ ≫ J.map i₁ + J.map p₂ ≫ J.map i₂ = 𝟙 (J.obj _)
      rw [← J.map_comp, ← J.map_comp, ← J.map_add, he, J.map_id]
    exact ⟨s, _, ⟨biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal b hb) ≪≫
      biprod.mapIso e (Iso.refl _) ≪≫ biprod.associator _ _ _⟩⟩

/-- A smoothing `A` without loops is, up to a shift, a direct summand of a formal direct sum of
shifted smoothings exactly when one of these has the arcs of `A`. -/
theorem exists_iso_biprod_iff [Nontrivial R] {M : Mat_ (ShiftedDotted R k)} :
    (∃ s D, Nonempty (M ≅ (Mat_.embedding _).obj (of R A s) ⊞ D)) ↔
      ∃ x, (M.X x).smoothing.pair = A.pair := by
  refine ⟨fun ⟨s, D, ⟨e⟩⟩ => ?_, fun ⟨x, hx⟩ => ?_⟩
  · by_contra! h
    let f : (Mat_.embedding _).obj (of R A s) ⟶ M := biprod.inl ≫ e.inv
    let g : M ⟶ (Mat_.embedding _).obj (of R A s) := e.hom ≫ biprod.fst
    have hfg : f ≫ g = 𝟙 _ := by simp [f, g]
    refine id_shiftedDotted_ne_zero (of R A s) ?_
    have h1 := congrFun (congrFun hfg PUnit.unit) PUnit.unit
    exact ((Mat_.id_apply_self ((Mat_.embedding _).obj (of R A s)) PUnit.unit).symm.trans
      h1.symm).trans (Finset.sum_eq_zero fun x _ => comp_eq_zero_of_pair_ne R (h x) _ _)
  · obtain ⟨D, ⟨e⟩⟩ := Mat_.exists_iso_biprod M x
    obtain ⟨s, D', ⟨e'⟩⟩ := exists_iso_biprod_of_pair_eq R hx (M.X x).shift
    exact ⟨s, _, ⟨e ≪≫ biprod.mapIso e' (Iso.refl _) ≪≫ biprod.associator _ _ _⟩⟩

end BarNatan.ShiftedDotted
