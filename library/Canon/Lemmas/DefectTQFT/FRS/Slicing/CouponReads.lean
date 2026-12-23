/-
A coupon of a planar network between passive strands, read as a path of pieces.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Network
import Canon.Lemmas.DefectTQFT.FRS.Slicing.TurnSlab
import Canon.Lemmas.RibbonGraph.Eval.ListObj

/-!
# Coupons between passive strands

A vertex or an edge with passive strands beside it reads as a path of pieces. The kernel of
the path is one when every passive strand keeps its colour and all legs of the coupon have one.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.couponHom`, `DefectTQFT.FrobeniusNetwork.couponSlab`: the morphism.
* `DefectTQFT.FrobeniusNetwork.CouponAdmits`: the colours.

## Main results

* `DefectTQFT.FrobeniusNetwork.exists_path_coupon`: the path.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj TangleB.RibbonCat Autonomous
  Autonomous.WordCat RibbonGraphB

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

/-- The colours at a coupon with `p` legs below and `q` above, behind `l` passive strands: the
passive strands keep theirs and all the legs have one. -/
def CouponAdmits (l p q : ℕ) (α β : List Bool) : Prop :=
  ∃ (L R : List Bool) (x : Bool), L.length = l ∧
    α = L ++ (List.replicate p x ++ R) ∧ β = L ++ (List.replicate q x ++ R)

/-- A path continued by a path. -/
def Path.andThen {p q : ℕ} (π : Path p q) : ∀ {r : ℕ}, Path q r → Path p r
  | _, .nil => π
  | _, .snoc π' s => .snoc (π.andThen π') s

/-- The count of a path continued by a path. -/
theorem Path.count_andThen {p q : ℕ} (π : Path p q) : ∀ {r : ℕ} (π' : Path q r) (F : Col p → ℕ),
    (π.andThen π').count F = π'.count (π.count F)
  | _, .nil, _ => rfl
  | _, .snoc π' s, F => by
    show s.count ((π.andThen π').count F) = s.count (π'.count (π.count F))
    rw [Path.count_andThen π π' F]

theorem couponAdmits_cons {l p q : ℕ} {α β : List Bool} {a b : Bool} :
    CouponAdmits (l + 1) p q (a :: α) (b :: β) ↔ b = a ∧ CouponAdmits l p q α β := by
  constructor
  · rintro ⟨L, R, x, hL, hα, hβ⟩
    obtain ⟨c, L, rfl⟩ := List.exists_cons_of_length_eq_add_one hL
    simp only [List.cons_append, List.cons.injEq] at hα hβ
    exact ⟨hβ.1.trans hα.1.symm, L, R, x, Nat.succ_injective hL, hα.2, hβ.2⟩
  · rintro ⟨rfl, L, R, x, hL, rfl, rfl⟩
    exact ⟨b :: L, R, x, congrArg Nat.succ hL, rfl, rfl⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : C)

/-- The colour of a coupon between the objects of the rows of its legs. -/
def couponHom {a b : List Bool}
    (g : tensorList ((row A a).map signedObj) ⟶ tensorList ((row A b).map signedObj)) :
    listObj signedObj (row A a) ⟶ listObj signedObj (row A b) :=
  (tensorListIso signedObj (row A a)).inv ≫ g ≫ (tensorListIso signedObj (row A b)).hom

/-- A morphism of rows between passive strands. -/
def couponSlab {a b : List Bool} (G : listObj signedObj (row A a) ⟶ listObj signedObj (row A b))
    (l r : List Bool) :
    listObj signedObj (row A l ++ (row A a ++ row A r)) ⟶
      listObj signedObj (row A l ++ (row A b ++ row A r)) :=
  listWhiskerLeft signedObj (row A l) ((appIso signedObj (row A a) (row A r)).hom ≫
    G ▷ listObj signedObj (row A r) ≫ (appIso signedObj (row A b) (row A r)).inv)

variable [FrobeniusObj A]

omit [RightRigidCategory C] in
/-- The morphism of a path continued by a path. -/
theorem Path.eval_andThen {p q : ℕ} (π : Path p q) : ∀ {r : ℕ} (π' : Path q r),
    (π.andThen π').eval A = π.eval A ≫ π'.eval A
  | _, .nil => (Category.comp_id _).symm
  | _, .snoc π' s => by
    show (π.andThen π').eval A ≫ s.eval A = π.eval A ≫ π'.eval A ≫ s.eval A
    rw [Path.eval_andThen π π', Category.assoc]

/-- The branching of `A` into a row of `n + 1` copies. -/
def branchRow : ∀ n : ℕ, (A ⟶ listObj signedObj (row A (List.replicate (n + 1) true)))
  | 0 => (ρ_ A).inv
  | n + 1 => Δ[A] ≫ A ◁ branchRow n

/-- The branching between the two products of a row. -/
theorem branch_comp_tensorListIso : ∀ (n : ℕ)
    (h : tensorList (List.replicate (n + 1) A) =
      tensorList ((row A (List.replicate (n + 1) true)).map signedObj)),
    branch A n ≫ eqToHom h ≫ (tensorListIso signedObj (row A (List.replicate (n + 1) true))).hom =
      branchRow A n
  | 0, h => by
    show 𝟙 A ≫ 𝟙 A ≫ (ρ_ A).inv ≫ A ◁ 𝟙 (𝟙_ C) = (ρ_ A).inv
    simp
  | n + 1, h => by
    have e : List.replicate (n + 1) A =
        (row A (List.replicate (n + 1) true)).map signedObj := by
      simp [row]
      rfl
    show (Δ[A] ≫ A ◁ branch A n) ≫ eqToHom h ≫ 𝟙 _ ≫
      A ◁ (tensorListIso signedObj (row A (List.replicate (n + 1) true))).hom =
        Δ[A] ≫ A ◁ branchRow A n
    rw [← branch_comp_tensorListIso n (congrArg tensorList e)]
    have he : eqToHom h = A ◁ eqToHom (congrArg tensorList e) := (whiskerLeft_eqToHom A _).symm
    erw [he, Category.id_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp]

open Classical in
/-- A branching before a row reads as comultiplications, and they give one colour to all legs. -/
theorem exists_branchPath (r : List Bool) : ∀ n : ℕ,
    ∃ π : Path (r.length + 1) (List.replicate (n + 1) true ++ r).length,
      branchRow A n ▷ listObj signedObj (row A r) ≫
          (appIso signedObj (row A (List.replicate (n + 1) true)) (row A r)).inv ≫
            (castIso signedObj (List.map_append).symm).hom ≫
              (rowIso A (List.replicate (n + 1) true ++ r)).hom =
        A ◁ (rowIso A r).hom ≫ π.eval A ∧
      ∀ (F : Col (r.length + 1) → ℕ) (T : Col (List.replicate (n + 1) true ++ r).length),
        (∀ (x : Bool) (t : Col r.length),
          List.ofFn (ofCol T) = List.replicate (n + 1) x ++ List.ofFn (ofCol t) →
            π.count F T = F (x, t)) ∧
        ((∀ (x : Bool) (t : Col r.length),
          List.ofFn (ofCol T) ≠ List.replicate (n + 1) x ++ List.ofFn (ofCol t)) →
            π.count F T = 0)
  | 0 => by
    refine ⟨Path.nil, ?_, fun F T => ?_⟩
    · show (ρ_ A).inv ▷ _ ≫ ((α_ A (𝟙_ C) _).hom ≫ A ◁ (λ_ _).hom) ≫ _ ≫
        (𝟙 A ⊗ₘ (rowIso A r).hom) = A ◁ (rowIso A r).hom ≫ 𝟙 (A ⊗ pow A r.length)
      simp
      exact Category.id_comp _
    · obtain ⟨a, u, rfl⟩ := exists_eq_col (n := r.length) T
      refine ⟨fun x t e => ?_, fun h => absurd (ofFn_ofCol_cons a u) (h a u)⟩
      have e' := (ofFn_ofCol_cons a u).symm.trans e
      simp only [List.replicate, List.cons_append, List.nil_append, List.cons.injEq] at e'
      rw [e'.1, ofFn_ofCol_injective e'.2]
      rfl
  | n + 1 => by
    obtain ⟨π, hπ, hk⟩ := exists_branchPath r n
    refine ⟨(Path.snoc .nil (.split r.length)).andThen π.cons, ?_, fun F T => ?_⟩
    · rw [Path.eval_andThen, Path.eval_cons]
      show (Δ[A] ≫ A ◁ branchRow A n) ▷ listObj signedObj (row A r) ≫
          ((α_ A _ _).hom ≫ A ◁ (appIso signedObj (row A (List.replicate (n + 1) true))
            (row A r)).inv) ≫ _ ≫
            (𝟙 A ⊗ₘ (rowIso A (List.replicate (n + 1) true ++ r)).hom) =
        A ◁ (rowIso A r).hom ≫ (𝟙 _ ≫ Δ[A] ▷ pow A r.length ≫ (α_ A A _).hom) ≫ A ◁ π.eval A
      have hc : (castIso signedObj (List.map_append (f := fun b : Bool => (A, b))
          (l₁ := List.replicate (n + 1 + 1) true) (l₂ := r)).symm).hom =
          A ◁ (castIso signedObj (List.map_append (f := fun b : Bool => (A, b))
            (l₁ := List.replicate (n + 1) true) (l₂ := r)).symm).hom :=
        castIso_cons signedObj (A, true) _
      have hπ' := congrArg (A ◁ ·) hπ
      simp only [MonoidalCategory.whiskerLeft_comp] at hπ'
      erw [hc]
      simp only [Category.id_comp, Category.assoc, comp_whiskerRight, id_tensorHom]
      erw [associator_naturality_middle_assoc, hπ']
      erw [MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right_assoc,
        ← whisker_exchange_assoc]
    · rw [Path.count_andThen]
      obtain ⟨a, T, rfl⟩ := exists_eq_col (n := (List.replicate (n + 1) true ++ r).length) T
      have hG : ∀ v : Col (r.length + 1),
          (Path.snoc Path.nil (Step.split r.length)).count F (a, v) =
            if a = v.1 then F (a, v.2) else 0 := fun _ => rfl
      erw [Path.count_cons π, funext hG]
      have eT : List.ofFn (ofCol (n := (List.replicate (n + 1) true ++ r).length + 1) (a, T)) =
          a :: List.ofFn (ofCol T) := ofFn_ofCol_cons a T
      obtain ⟨h1, h2⟩ := hk (fun v => if a = v.1 then F (a, v.2) else 0) T
      refine ⟨fun x t e => ?_, fun hne => ?_⟩
      · have e' := eT.symm.trans e
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at e'
        rw [h1 x t e'.2, if_pos e'.1, e'.1]
      · by_cases hx : ∃ (x : Bool) (t : Col r.length),
            List.ofFn (ofCol T) = List.replicate (n + 1) x ++ List.ofFn (ofCol t)
        · obtain ⟨x, t, hy⟩ := hx
          rw [h1 x t hy, if_neg]
          rintro rfl
          refine hne a t (eT.trans ?_)
          rw [hy]
          rfl
        · exact h2 fun x t e => hx ⟨x, t, e⟩

/-- A vertex before a row. -/
theorem exists_path_vertex (r : List Bool) (n : ℕ)
    {g : tensorList ((row A []).map signedObj) ⟶
      tensorList ((row A (List.replicate (n + 1) true)).map signedObj)}
    (hg : Arrow.mk g = Arrow.mk (fan A n)) :
    ∃ π : Path r.length (List.replicate (n + 1) true ++ r).length,
      Reads A (v := row A r) (w := row A (List.replicate (n + 1) true) ++ row A r)
        (couponSlab A (couponHom A g) [] r) (π.eval A) ∧
      ∀ H T, π.kernel H T = if ∃ x, List.ofFn (ofCol T) =
        List.replicate (n + 1) x ++ List.ofFn (ofCol H) then 1 else 0 := by
  classical
  obtain ⟨π, hπ, hk⟩ := exists_branchPath A r n
  have hb : tensorList (List.replicate (n + 1) A) =
      tensorList ((row A (List.replicate (n + 1) true)).map signedObj) :=
    congrArg (fun f : Arrow C => f.right) hg.symm
  have hg' : g = fan A n ≫ eqToHom hb := by
    obtain ⟨h₁, h₂, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 hg
    rw [e]
    exact Category.id_comp _
  refine ⟨(Path.snoc .nil (.create r.length)).andThen π, ?_, fun H T => ?_⟩
  · refine ⟨r, _, rfl, List.map_append.symm, rfl, rfl, ?_⟩
    simp only [castIso_refl, Iso.refl_hom, eqToHom_refl, Category.id_comp]
    erw [← Category.assoc, ← Category.assoc, Iso.eq_comp_inv, Iso.eq_comp_inv, Category.assoc,
      Path.eval_andThen]
    show ((λ_ _).inv ≫ (𝟙 (𝟙_ C) ≫ g ≫ (tensorListIso signedObj _).hom) ▷ _ ≫
      (appIso signedObj _ _).inv) ≫ _ = _
    rw [Category.id_comp, hg', fan, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc]
    erw [branch_comp_tensorListIso, comp_whiskerRight]
    simp only [Category.assoc]
    erw [hπ]
    show _ = (rowIso A r).hom ≫ (𝟙 _ ≫ (λ_ (pow A r.length)).inv ≫ η[A] ▷ pow A r.length) ≫ _
    erw [← whisker_exchange_assoc]
    erw [Category.id_comp, Category.assoc]
    exact (leftUnitor_inv_naturality_assoc _ _).symm
  · show ((Path.snoc .nil (.create r.length)).andThen π).count _ T = _
    rw [Path.count_andThen]
    split
    · next h =>
      obtain ⟨x, hx⟩ := h
      exact ((hk _ T).1 x H hx).trans (if_pos rfl)
    · next h =>
      by_cases hx : ∃ (x : Bool) (t : Col r.length),
          List.ofFn (ofCol T) = List.replicate (n + 1) x ++ List.ofFn (ofCol t)
      · obtain ⟨x, t, hy⟩ := hx
        refine ((hk _ T).1 x t hy).trans (if_neg fun ht => ?_)
        exact h ⟨x, by rwa [ht] at hy⟩
      · exact (hk _ T).2 fun x t e => hx ⟨x, t, e⟩

/-- An edge at the start of a row reads as a pairing there. -/
theorem reads_edge (r : List Bool)
    {g : tensorList ((row A [true, true]).map signedObj) ⟶ tensorList ((row A []).map signedObj)}
    (hg : g = pairing A) :
    Reads A (v := row A (true :: true :: r)) (w := row A r)
      (couponSlab A (couponHom A g) [] r) ((Path.cap r.length).eval A) := by
  subst hg
  refine reads_of_comp_eq A (l := true :: true :: r) (m := r) ?_
  rw [Path.eval_cap]
  refine Eq.trans ?_ ((close_pair_tensorHom A (𝟙 A) (𝟙 A) (rowIso A r).hom (pairing A)).trans ?_)
  · show ((A ◁ (A ◁ (λ_ _).inv ≫ (α_ A (𝟙_ C) _).inv) ≫ (α_ A (A ⊗ 𝟙_ C) _).inv) ≫
      ((A ◁ ((A ◁ 𝟙 (𝟙_ C)) ≫ (ρ_ A).hom) ≫ 𝟙 _) ≫ pairing A ≫ 𝟙 (𝟙_ C)) ▷ _ ≫ (λ_ _).hom) ≫
        _ = _
    simp only [Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id, id_tensorHom]
  · rfl

open Classical in
/-- A path with a given colour kernel, with the lengths of its rows rewritten. -/
theorem exists_path_cast {p p' q q' : ℕ} (hp : p = p')
    (hq : q = q') {v w : List (C × Bool)} {f : listObj signedObj v ⟶ listObj signedObj w}
    (P : List Bool → List Bool → Prop)
    (h : ∃ π : Path p q, Reads A f (π.eval A) ∧ ∀ H T, π.kernel H T =
      if P (List.ofFn (ofCol H)) (List.ofFn (ofCol T)) then 1 else 0) :
    ∃ π : Path p' q', Reads A f (π.eval A) ∧ ∀ H T, π.kernel H T =
      if P (List.ofFn (ofCol H)) (List.ofFn (ofCol T)) then 1 else 0 := by
  subst hp hq
  exact h

open Classical in
/-- A coupon of a network before a row. -/
theorem exists_path_coupon_start (a b : List Bool)
    (g : tensorList ((row A a).map signedObj) ⟶ tensorList ((row A b).map signedObj))
    (h : (∃ n, a = [] ∧ b = List.replicate (n + 1) true ∧ Arrow.mk g = Arrow.mk (fan A n)) ∨
      a = [true, true] ∧ b = [] ∧ Arrow.mk g = Arrow.mk (pairing A))
    (r : List Bool) :
    ∃ π : Path (a ++ r).length (b ++ r).length,
      Reads A (couponSlab A (couponHom A g) [] r) (π.eval A) ∧
      ∀ H T, π.kernel H T = if CouponAdmits 0 a.length b.length (List.ofFn (ofCol H))
        (List.ofFn (ofCol T)) then 1 else 0 := by
  rcases h with ⟨n, rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩
  · obtain ⟨π, hπ, hk⟩ := exists_path_vertex A r n e
    refine ⟨π, hπ, fun H T => (hk H T).trans ?_⟩
    congr 1
    rw [eq_iff_iff]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨[], List.ofFn (ofCol H), x, rfl, rfl, by simpa using hx⟩
    · rintro ⟨L, R, x, hL, hα, hβ⟩
      obtain rfl := List.length_eq_zero_iff.1 hL
      simp only [List.nil_append, List.length_nil, List.replicate_zero,
        List.length_replicate] at hα hβ
      refine ⟨x, hβ.trans ?_⟩
      rw [show List.ofFn (ofCol H) = R from hα]
  · have hg : g = pairing A := (Arrow.mk_inj _ _).1 e
    refine ⟨Path.cap r.length, reads_edge A r hg, fun H T => ?_⟩
    obtain ⟨a, H₁, rfl⟩ := exists_eq_col H
    obtain ⟨b, t, rfl⟩ := exists_eq_col H₁
    refine (Path.kernel_cap r.length t T a b).trans ?_
    congr 1
    rw [eq_iff_iff]
    have eH : List.ofFn (ofCol (n := r.length + 1 + 1) (a, b, t)) =
        a :: b :: List.ofFn (ofCol t) :=
      (ofFn_ofCol_cons _ _).trans (congrArg _ (ofFn_ofCol_cons _ _))
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], List.ofFn (ofCol T), a, rfl, eH, rfl⟩
    · rintro ⟨L, R, x, hL, hα, hβ⟩
      obtain rfl := List.length_eq_zero_iff.1 hL
      have e' := eH.symm.trans hα
      simp only [List.nil_append, List.length_cons, List.length_nil, List.replicate,
        List.cons_append, List.cons.injEq] at e' hβ
      exact ⟨e'.1.trans e'.2.1.symm, ofFn_ofCol_injective (hβ.trans e'.2.2.symm)⟩

open Classical in
/-- **A coupon of a network between passive strands.** -/
theorem exists_path_coupon (a b : List Bool)
    (g : tensorList ((row A a).map signedObj) ⟶ tensorList ((row A b).map signedObj))
    (h : (∃ n, a = [] ∧ b = List.replicate (n + 1) true ∧ Arrow.mk g = Arrow.mk (fan A n)) ∨
      a = [true, true] ∧ b = [] ∧ Arrow.mk g = Arrow.mk (pairing A))
    (r : List Bool) : ∀ l : List Bool,
    ∃ π : Path (l ++ (a ++ r)).length (l ++ (b ++ r)).length,
      Reads A (couponSlab A (couponHom A g) l r) (π.eval A) ∧
      ∀ H T, π.kernel H T = if CouponAdmits l.length a.length b.length (List.ofFn (ofCol H))
        (List.ofFn (ofCol T)) then 1 else 0
  | [] => exists_path_coupon_start A a b g h r
  | c :: l => by
    obtain ⟨π, hπ, hk⟩ := exists_path_coupon a b g h r l
    refine ⟨π.cons, ?_, fun H T => ?_⟩
    · rw [Path.eval_cons]
      exact hπ.cons A c
    · obtain ⟨a', H, rfl⟩ := exists_eq_col H
      obtain ⟨b', T, rfl⟩ := exists_eq_col T
      refine (Path.kernel_cons π a' b' H T).trans ?_
      erw [hk H T, ofFn_ofCol_cons a' H, ofFn_ofCol_cons b' T]
      simp only [List.length_cons, couponAdmits_cons, ite_and]

end DefectTQFT.FrobeniusNetwork

end
