/-
Delooping a circle beside any disoriented smoothing.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ClosedSpan
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Delooping beside a smoothing

A circle without marks beside a smoothing `T`, with marks or without, is isomorphic to two copies
of `T`: below are the discs with no dot and one dot beside the product, above those with one and
none.  So circles can be removed from any object, for every ring and every unit `ω`.

## Main definitions and results

* `ClarkMorrisonWalker.DisorientedSurface.addSphere`: a surface with a free sphere.
* `ClarkMorrisonWalker.DeloopBeside.cupBeside`, `capBeside`: discs beside a product.
* `ClarkMorrisonWalker.DisCob.deloopBesideIso`: the isomorphism, in formal sums.
* `ClarkMorrisonWalker.DisCob.deloopBesideIso_mem_ofDegree`: it has degree zero after the shifts.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open CategoryTheory Sum LocalPicture DisorientedSurface

variable {R : Type} [CommRing R] {ω : Rˣ} {S T : DisorientedSmoothing}

namespace DisorientedSurface

/-- The surface with a free sphere with `d` dots beside it. -/
def addSphere (M : DisorientedSurface S T) (d : ℕ) : DisorientedSurface S T where
  Seam := M.Seam
  Region := Option M.Region
  seamOf := M.seamOf
  regionOf p := some (M.regionOf p)
  regionOf_step p q h := congrArg some (M.regionOf_step p q h)
  euler r := r.elim 2 M.euler
  dots r := r.elim d M.dots
  seam_ends := M.seam_ends
  exists_genus r := by
    rcases r with _ | r
    · refine ⟨0, ?_⟩
      have : IsEmpty {p // some (M.regionOf p) = (none : Option M.Region)} :=
        ⟨fun p => Option.some_ne_none _ p.2⟩
      have : IsEmpty (BoundaryCurveOf M.seamOf (fun p => some (M.regionOf p)) none) :=
        ⟨fun q => Quot.inductionOn q fun p => isEmptyElim p⟩
      rw [Nat.card_of_isEmpty]
      rfl
    · obtain ⟨g, hg⟩ := M.exists_genus r
      refine ⟨g, hg.trans ?_⟩
      congr 2
      exact (Nat.card_congr (Quot.congr (Equiv.subtypeEquivRight fun p => Option.some_inj)
        fun p q => Iff.rfl)).symm

end DisorientedSurface

namespace DeloopBeside

variable (T)

/-- A smoothing with one circle more. -/
abbrev withCircle : DisorientedSmoothing :=
  T.disjointUnion (DisorientedSmoothing.ofCircles Unit)

/-- The product with a disc with `e` dots under the new circle. -/
def capBeside (e : ℕ) : DisorientedSurface (withCircle T) T :=
  (disc.withDots fun _ => e).insertPicture T

/-- The product with a disc with `d` dots over the new circle. -/
def cupBeside (d : ℕ) : DisorientedSurface T (withCircle T) :=
  ((DisorientedSurface.product T).addSphere d).puncture fun _ : Unit => none

/-- A sphere beside a product, erased, leaves the product. -/
theorem addSphere_eraseRegion_isHomeomorphic (k : ℕ) :
    (((DisorientedSurface.product T).addSphere k).eraseRegion none
        fun _ => Option.some_ne_none _).IsHomeomorphic (DisorientedSurface.product T) := by
  let e : {r : Option (DisorientedSurface.product T).Region // r ≠ none} ≃
      (DisorientedSurface.product T).Region :=
    { toFun := fun r => r.1.get (Option.ne_none_iff_isSome.1 r.2)
      invFun := fun r => ⟨some r, Option.some_ne_none r⟩
      left_inv := fun r => Subtype.ext (Option.some_get _)
      right_inv := fun r => rfl }
  refine ⟨Equiv.refl _, e, fun m => rfl, fun p => ?_, ?_, ?_⟩
  · rcases p with c | c | z <;> rfl
  all_goals rintro ⟨_ | r, hr'⟩
  all_goals first | rfl | exact absurd rfl hr'

/-- A free sphere beside a product. -/
theorem ofSurface_product_addSphere (k : ℕ) :
    (DisCob.ofSurface ((DisorientedSurface.product T).addSphere k) :
        (DisCob.of T : DisCob R ω) ⟶ DisCob.of T) = if k = 1 then 𝟙 _ else 0 := by
  let M := (DisorientedSurface.product T).addSphere k
  have hr : ∀ p, M.regionOf p ≠ none := fun p => Option.some_ne_none _
  rcases k with _ | _ | k
  · rw [if_neg (by omega)]
    exact ofSurface_eq_zero_of_sphere M none hr rfl rfl
  · rw [if_pos rfl, ofSurface_eq_erase_of_dottedSphere M none hr rfl rfl,
      ← DisCob.ofSurface_product]
    exact congrArg DisCob.ofCobordism (Quotient.sound (addSphere_eraseRegion_isHomeomorphic T 1))
  · rw [if_neg (by omega)]
    exact ofSurface_eq_zero_of_two_le_dots M none (Nat.le_add_left 2 k)

/-- A disc over the circle glued to one under it is a sphere beside the product. -/
theorem cupBeside_comp_capBeside_isHomeomorphic (d e : ℕ) :
    ((cupBeside T d).comp (capBeside T e)).IsHomeomorphic
      ((DisorientedSurface.product T).addSphere (d + e)) := by
  let X := (DisorientedSurface.product T).addSphere d
  let P := disc.withDots fun _ => e
  let M := (DisorientedSurface.product T).addSphere (d + e)
  let _ : IsEmpty P.Seam := inferInstanceAs (IsEmpty PEmpty.{1})
  let _ : Fintype P.Region := (inferInstance : Fintype Unit)
  have : Subsingleton P.Region := inferInstanceAs (Subsingleton Unit)
  let _ : Fintype X.Region := Fintype.ofFinite _
  let ρ : Unit → X.Region := fun _ => none
  show ((X.puncture ρ).comp (P.insertPicture T)).IsHomeomorphic M
  refine X.puncture_comp_isHomeomorphic ρ P (Equiv.refl _) (fun _ => rfl) id id (fun _ => none)
    (fun _ => rfl) (fun p => by rcases p with c | c | z <;> rfl) (fun _ => rfl)
    (fun k => ⟨k, rfl⟩)
    (fun _ => rfl) (fun x => ?_) fun x => ?_
  · refine Eq.trans ?_ (congrArg₂ (· + ·) (sum_ite_id (K := X.Region)
      (fun y => X.euler y - (Nat.card {k // ρ k = y} : ℤ)) x)
      (Fintype.sum_subsingleton _ ())).symm
    rw [show (Nat.card {k // ρ k = x} : ℤ) = if (none : X.Region) = x then 1 else 0 from
      natCard_const_eq (none : X.Region) x]
    exact (sub_add_cancel _ _).symm
  · refine Eq.trans ?_ (congrArg₂ (· + ·) (sum_ite_id (K := X.Region) X.dots x)
      (Fintype.sum_subsingleton _ ())).symm
    rcases x with _ | x
    · exact (congrArg (d + ·) (if_pos rfl)).symm
    · exact ((congrArg ((DisorientedSurface.product T).dots x + ·)
        (if_neg (Option.some_ne_none x).symm)).trans (add_zero _)).symm

/-- A disc over the circle followed by one under it. -/
theorem cupBeside_comp_capBeside (d e : ℕ) :
    (DisCob.ofSurface (cupBeside T d) : (DisCob.of T : DisCob R ω) ⟶ _) ≫
        DisCob.ofSurface (capBeside T e) =
      if d + e = 1 then 𝟙 _ else 0 :=
  (SplitSlide.ofSurface_comp (cupBeside_comp_capBeside_isHomeomorphic T d e)).trans
    (ofSurface_product_addSphere T (d + e))

variable {T}

/-- A surface followed by a disc over a new circle. -/
theorem comp_cupBeside (A : DisorientedSurface S T) (d : ℕ) :
    (A.comp (cupBeside T d)).IsHomeomorphic ((A.addSphere d).puncture fun _ : Unit => none) := by
  let G := cupBeside T d
  let M := (A.addSphere d).puncture fun _ : Unit => (none : Option A.Region)
  let _ : Fintype T.Circle := Fintype.ofFinite _
  let _ : Fintype T.Source := Fintype.ofFinite _
  let _ : Fintype A.Region := Fintype.ofFinite _
  let _ : Fintype G.Region :=
    (inferInstance : Fintype (Option (T.Circle ⊕ T.Source × Bool)))
  let up : T.Circle ⊕ T.Source × Bool → A.Region :=
    Sum.elim (fun c => A.regionOf (inr (inl c)))
      fun x => A.regionOf (sidePiece A.seamOf (inr (inl x.1)) x.2)
  have hstrip : ∀ (t : T.Sink) i,
      A.regionOf (sidePiece A.seamOf (inr (inr t)) i) = up (inr (T.interval.symm (t, i))) :=
    fun t i => (A.regionOf_step _ _ (.inr ⟨T.interval.symm (t, i), rfl, by simp⟩)).symm
  let φ : A.Seam ⊕ T.Mark → A.Seam := Sum.elim id fun m => A.seamOf (inr m)
  let ψ : A.Region ⊕ Option (T.Circle ⊕ T.Source × Bool) → Option A.Region :=
    Sum.elim some (Option.map up)
  refine comp_isHomeomorphic_of (f := A) (g := G) (M := M) φ inl ψ
    (fun r => r.elim (inr none) inl) (fun m => rfl) (fun c => rfl) ?_ (fun _ => rfl) ?_ ?_ ?_
    (fun m => rfl) ?_ (fun c => rfl) ?_ (fun z i => rfl) ?_ (fun r => ?_) fun r => ?_
  · rintro (s | t) i
    · rfl
    · exact congrArg some (hstrip t i)
  · rintro (_ | r) <;> rfl
  · rintro (z | m)
    · rfl
    · exact (Quot.sound ⟨m, rfl, rfl⟩).symm
  · rintro (r | _ | (c | ⟨s, i⟩))
    · rfl
    · rfl
    · exact (Quot.sound (.inl ⟨c, rfl, rfl⟩)).symm
    · exact (Quot.sound (.inr ⟨inl s, i, rfl, rfl⟩)).symm
  · rintro ((s | s) | (t | t))
    exacts [rfl, s.elim, rfl, t.elim]
  · rintro (c | k) <;> rfl
  · rintro (s | t) i
    · rfl
    · exact congrArg some (hstrip t i).symm
  · have hg : (∑ a : Option (T.Circle ⊕ T.Source × Bool), if ψ (inr a) = r then G.euler a else 0) =
        (if none = r then (1 : ℤ) else 0) +
          ∑ x : T.Source × Bool, if some (up (inr x)) = r then (1 : ℤ) else 0 := by
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) (ite_congr rfl (fun _ => ?_) fun _ => rfl) ?_
      · show (2 : ℤ) - (Nat.card {_k : Unit // (none : Option (T.Circle ⊕ T.Source × Bool)) = none}
          : ℤ) = 1
        rw [natCard_const_eq, if_pos rfl]
        norm_num
      · have hn : ∀ a : T.Circle ⊕ T.Source × Bool,
            G.euler (some a) = (DisorientedSurface.product T).euler a := fun a => by
          show (DisorientedSurface.product T).euler a -
            (Nat.card {_k : Unit // (none : Option (T.Circle ⊕ T.Source × Bool)) = some a} : ℤ) = _
          rw [natCard_const_eq, if_neg (Option.some_ne_none a).symm, sub_zero]
        rw [Finset.sum_eq_zero fun c _ => by erw [hn (inl c)]; exact ite_self 0, zero_add]
        exact Finset.sum_congr rfl fun x _ => ite_congr rfl (fun _ => hn (inr x)) fun _ => rfl
    erw [hg]
    have hT : (∑ x : (T.Source × Bool), if ψ (inl (A.regionOf
        (sidePiece A.seamOf (inr (inl x.1)) x.2))) = r then (1 : ℤ) else 0) =
        ∑ x : T.Source × Bool, if some (up (inr x)) = r then (1 : ℤ) else 0 := rfl
    refine Eq.trans ?_ (congrArg₂ (· - ·)
      (congrArg (· + _) (sum_ite_some (K := A.Region) A.euler r)) hT).symm
    rcases r with _ | r
    · erw [if_pos rfl]
      show (2 : ℤ) - (Nat.card {_k : Unit // (none : Option A.Region) = none} : ℤ) = 0 + (1 + _) - _
      rw [natCard_const_eq, if_pos rfl]
      ring
    · erw [if_neg (Option.some_ne_none r).symm]
      show A.euler r - (Nat.card {_k : Unit // (none : Option A.Region) = some r} : ℤ) =
        A.euler r + (0 + _) - _
      rw [natCard_const_eq, if_neg (Option.some_ne_none r).symm]
      ring
  · have hD : (∑ a : Option (T.Circle ⊕ T.Source × Bool), if ψ (inr a) = r then G.dots a else 0) =
        if (none : Option A.Region) = r then d else 0 := by
      rw [Fintype.sum_option]
      refine (congrArg (_ + ·) (Finset.sum_eq_zero fun a _ => ?_)).trans (add_zero _)
      exact ite_self 0
    refine Eq.trans ?_ (congrArg₂ (· + ·) (sum_ite_some (K := A.Region) A.dots r) hD).symm
    rcases r with _ | r
    · exact ((congrArg (0 + ·) (if_pos rfl)).trans (zero_add d)).symm
    · exact ((congrArg (A.dots r + ·) (if_neg (Option.some_ne_none r).symm)).trans
        (add_zero _)).symm

/-- A circle cut into a region is a tube to a new sphere: one surface closed by a tube, which
closed by the two pairs of discs has the dot on the sphere, or on the region. -/
theorem exists_punctureCut (A : DisorientedSurface S T) (a : A.Region) :
    ∃ f : DisorientedSurface S
        ((withCircle T).disjointUnion (DisorientedSmoothing.ofCircles Bool)),
      (f.comp (tube.insertPicture (withCircle T))).IsHomeomorphic (A.puncture fun _ : Unit => a) ∧
      (f.comp (dottedFirst.insertPicture (withCircle T))).IsHomeomorphic
        ((A.addSphere 1).puncture fun _ : Unit => none) ∧
      (f.comp (dottedSecond.insertPicture (withCircle T))).IsHomeomorphic
        (((A.addDot a).addSphere 0).puncture fun _ : Unit => none) := by
  let X := (A.addSphere 0).puncture fun _ : Unit => (none : Option A.Region)
  let _ : Fintype A.Region := Fintype.ofFinite _
  let _ : Fintype X.Region := (inferInstance : Fintype (Option A.Region))
  have hsum : ∀ {α : Type} [AddCommMonoid α] (g : Option A.Region → α) (r : A.Region),
      (∑ x : Option A.Region, if x.getD a = r then g x else 0) =
        (if a = r then g none else 0) + g (some r) := by
    intro α _ g r
    rw [Fintype.sum_option]
    simp
  have hn : ∀ x : Option A.Region, X.euler x = x.elim 1 A.euler := fun x => by
    show x.elim 2 A.euler - (Nat.card {_k : Unit // (none : Option A.Region) = x} : ℤ) = _
    rw [natCard_const_eq]
    rcases x with _ | x
    · rw [if_pos rfl]; rfl
    · rw [if_neg (Option.some_ne_none x).symm, sub_zero]; rfl
  obtain ⟨f, hM, hA, hB⟩ := exists_neckCut (X := X) (M := A.puncture fun _ : Unit => a)
    none (some a) (Equiv.refl _) (fun m => rfl) (fun x : Option A.Region => x.getD a) some
    (fun _ => rfl) (by rintro (c | (c | k) | ⟨z, i⟩) <;> rfl) rfl
    (by rintro (_ | x); exacts [.inr ⟨.inl rfl, .inr rfl⟩, .inl rfl]) (fun r => by
      show A.euler r - (Nat.card {_k : Unit // a = r} : ℤ) = _
      refine Eq.trans ?_ (congrArg (· - _) (hsum X.euler r)).symm
      erw [natCard_const_eq, hn, hn]
      show _ = (if a = r then (1 : ℤ) else 0) + A.euler r - if a = r then 2 else 0
      split_ifs <;> ring) fun r => by
      refine Eq.trans ?_ (hsum X.dots r).symm
      show A.dots r = (if a = r then 0 else 0) + A.dots r
      simp
  refine ⟨f, hM, hA.trans ⟨Equiv.refl _, Equiv.refl _, fun m => rfl,
      fun p => by rcases p with c | (c | k) | ⟨z, i⟩ <;> rfl, fun x => rfl, fun x => ?_⟩,
    hB.trans ⟨Equiv.refl _, Equiv.refl _, fun m => rfl,
      fun p => by rcases p with c | (c | k) | ⟨z, i⟩ <;> rfl, fun x => rfl, fun x => ?_⟩⟩
  · rcases x with _ | x
    · exact (congrArg (0 + ·) (if_pos (t := 1) (e := 0) rfl)).symm
    · exact ((congrArg (A.dots x + ·) (if_neg (Option.some_ne_none x))).trans (add_zero _)).symm
  · rcases x with _ | x
    · exact (congrArg (0 + ·) (if_neg (t := 1) (e := 0) (Option.some_ne_none a).symm)).symm
    · exact (congrArg (A.dots x + ·) (ite_congr (propext ⟨fun h => Option.some.inj h,
        fun h => congrArg some h⟩) (fun _ => rfl) fun _ => rfl)).symm

/-- **A circle cut out of a region**: a circle added in a region is the sum of the surface with a
dotted disc over it and the surface with a dot more and a disc over it. -/
theorem ofSurface_puncture_eq (A : DisorientedSurface S T) (a : A.Region) :
    (DisCob.ofSurface (A.puncture fun _ : Unit => a) :
        (DisCob.of S : DisCob R ω) ⟶ DisCob.of (withCircle T)) =
      DisCob.ofSurface ((A.addSphere 1).puncture fun _ : Unit => none) +
        DisCob.ofSurface (((A.addDot a).addSphere 0).puncture fun _ : Unit => none) := by
  obtain ⟨f, hM, hA, hB⟩ := exists_punctureCut A a
  exact ofSurface_eq_add_of_tube hM hA hB

variable (T) in
/-- The product is the cap without dots with the circle cut back in. -/
theorem product_isHomeomorphic_puncture :
    (DisorientedSurface.product (withCircle T)).IsHomeomorphic
      ((capBeside T 0).puncture fun _ : Unit => inr ()) := by
  let eZ : (withCircle T).Mark ≃ T.Mark ⊕ PEmpty.{1} :=
    ((Equiv.sumEmpty T.Source PEmpty.{1}).sumCongr (Equiv.sumEmpty T.Sink PEmpty.{1})).trans
      (Equiv.sumEmpty T.Mark PEmpty.{1}).symm
  let eR : (T.Circle ⊕ Unit) ⊕ (T.Source ⊕ PEmpty.{1}) × Bool ≃
      (T.Circle ⊕ T.Source × Bool) ⊕ Unit :=
    { toFun := Sum.elim (Sum.map inl id) fun x => inl (inr (x.1.elim id PEmpty.elim, x.2))
      invFun := Sum.elim (Sum.elim (fun c => inl (inl c)) fun x => inr (inl x.1, x.2))
        fun u => inl (inr u)
      left_inv := by rintro ((c | u) | ⟨s | s, i⟩); exacts [rfl, rfl, rfl, s.elim]
      right_inv := by rintro ((c | ⟨s, i⟩) | u) <;> rfl }
  refine ⟨eZ, eR, ?_, ?_, ?_, ?_⟩
  · rintro (((s | s) | (t | t)) | ((s | s) | (t | t)))
    exacts [rfl, s.elim, rfl, t.elim, rfl, s.elim, rfl, t.elim]
  · rintro ((c | u) | (c | u) | ⟨(s | s) | (t | t), i⟩)
    exacts [rfl, rfl, rfl, rfl, rfl, s.elim, rfl, t.elim]
  · rintro ((c | u) | ⟨s | s, i⟩)
    · show (0 : ℤ) -
        (Nat.card {_k : Unit // (inr () : (capBeside T 0).Region) = inl (inl c)} : ℤ) = 0
      erw [natCard_const_eq, if_neg inr_ne_inl]
      norm_num
    · show (1 : ℤ) - (Nat.card {_k : Unit // (inr () : (capBeside T 0).Region) = inr ()} : ℤ) = 0
      erw [natCard_const_eq, if_pos rfl]
      norm_num
    · show (1 : ℤ) -
        (Nat.card {_k : Unit // (inr () : (capBeside T 0).Region) = inl (inr (s, i))} : ℤ) = 1
      erw [natCard_const_eq, if_neg inr_ne_inl]
      norm_num
    · exact s.elim
  · rintro ((c | u) | ⟨s | s, i⟩)
    exacts [rfl, rfl, rfl, s.elim]

variable (T) in
/-- The cylinder over a circle beside `T` is one surface closed by a tube, which closed by the two
pairs of discs is a disc under the circle followed by one over it, one of the two dotted. -/
theorem exists_cylinderCut :
    ∃ f : DisorientedSurface (withCircle T)
        ((withCircle T).disjointUnion (DisorientedSmoothing.ofCircles Bool)),
      (f.comp (tube.insertPicture (withCircle T))).IsHomeomorphic
        (DisorientedSurface.product (withCircle T)) ∧
      (f.comp (dottedFirst.insertPicture (withCircle T))).IsHomeomorphic
        ((capBeside T 0).comp (cupBeside T 1)) ∧
      (f.comp (dottedSecond.insertPicture (withCircle T))).IsHomeomorphic
        ((capBeside T 1).comp (cupBeside T 0)) := by
  obtain ⟨f, hM, hY, hY'⟩ := exists_punctureCut (capBeside T 0) (inr ())
  refine ⟨f, hM.trans (product_isHomeomorphic_puncture T).symm,
    hY.trans (comp_cupBeside _ _).symm, ?_⟩
  suffices h : ((((capBeside T 0).addDot (inr ())).addSphere 0).puncture
      fun _ : Unit => none).IsHomeomorphic (((capBeside T 1).addSphere 0).puncture
      fun _ : Unit => none) from hY'.trans (h.trans (comp_cupBeside (capBeside T 1) 0).symm)
  refine ⟨Equiv.refl _, Equiv.refl _, fun m => rfl,
    fun p => by rcases p with (c | u) | (c | k) | ⟨z | z, i⟩ <;> rfl, fun x => rfl, fun x => ?_⟩
  rcases x with _ | ((c | x) | u)
  · rfl
  · exact (congrArg (0 + ·) (if_neg (t := 1) (e := 0) inl_ne_inr)).symm
  · exact (congrArg (0 + ·) (if_neg (t := 1) (e := 0) inl_ne_inr)).symm
  · exact (congrArg (0 + ·) (if_pos (t := 1) (e := 0) rfl)).symm

variable (T) in
/-- The two ways of putting one dot on the discs make the product. -/
theorem id_withCircle :
    𝟙 (DisCob.of (withCircle T) : DisCob R ω) =
      (DisCob.ofSurface (capBeside T 0) : (DisCob.of (withCircle T) : DisCob R ω) ⟶ _) ≫
          DisCob.ofSurface (cupBeside T 1) +
        DisCob.ofSurface (capBeside T 1) ≫ DisCob.ofSurface (cupBeside T 0) := by
  obtain ⟨f, hM, hY, hY'⟩ := exists_cylinderCut T
  rw [← DisCob.ofSurface_product, ofSurface_eq_add_of_tube hM hY hY']
  exact congrArg₂ (· + ·) (SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)).symm
    (SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)).symm

end DeloopBeside

namespace DisCob

open DeloopBeside

variable (R ω T) in
/-- **Delooping beside a smoothing**: `T` with a circle is two copies of `T`. -/
def deloopBesideIso :
    (⟨Unit, fun _ => of (withCircle T)⟩ : Mat_ (DisCob R ω)) ≅ ⟨Bool, fun _ => of T⟩ where
  hom := fun _ b => ofSurface (capBeside T (if b then 1 else 0))
  inv := fun b _ => ofSurface (cupBeside T (if b then 0 else 1))
  hom_inv_id := by
    funext i j
    cases i; cases j
    rw [Mat_.id_apply_self]
    show ∑ b : Bool, ofSurface (capBeside T (if b then 1 else 0)) ≫
      ofSurface (cupBeside T (if b then 0 else 1)) = _
    rw [Fintype.sum_bool, add_comm]
    exact (id_withCircle T).symm
  inv_hom_id := by
    funext i j
    show ∑ _u : Unit, ofSurface (cupBeside T (if i then 0 else 1)) ≫
      ofSurface (capBeside T (if j then 1 else 0)) = _
    rw [Fintype.sum_unique, cupBeside_comp_capBeside]
    by_cases h : i = j
    · subst h
      rw [if_pos (by cases i <;> rfl), Mat_.id_apply_self]
    · rw [if_neg (by cases i <;> cases j <;> simp at h ⊢), Mat_.id_apply_of_ne _ _ _ h]

/-- The disc under the new circle has degree one less twice its dots. -/
theorem degree_capBeside (e : ℕ) : (capBeside T e).degree = 1 - 2 * (e : ℤ) := by
  refine (DisorientedSurface.degree_insertPicture T (disc.withDots fun _ => e)).trans ?_
  rw [DisorientedSurface.degree, DisorientedSurface.eulerChar,
    Nat.card_eq_zero.2 (.inl inferInstance)]
  show ((∑ᶠ _r : Unit, (1 : ℤ)) - 0) - 2 * (∑ᶠ _r : Unit, (e : ℤ)) = _
  simp [finsum_unique]

/-- The disc over the new circle has degree one less twice its dots. -/
theorem degree_cupBeside (d : ℕ) : (cupBeside T d).degree = 1 - 2 * (d : ℤ) := by
  have hp := DisorientedSurface.degree_product T
  rw [DisorientedSurface.degree, DisorientedSurface.eulerChar,
    DisorientedSurface.natCard_entry] at hp
  rw [DisorientedSurface.degree, DisorientedSurface.eulerChar, DisorientedSurface.natCard_entry]
  let _ : Fintype (DisorientedSurface.product T).Region := Fintype.ofFinite _
  let P := DisorientedSurface.product T
  have hs : Nat.card (withCircle T).Source = Nat.card T.Source :=
    Nat.card_congr (Equiv.sumEmpty T.Source PEmpty.{1})
  have he : ∑ᶠ r, (cupBeside T d).euler r = 1 + ∑ᶠ r, P.euler r := by
    show ∑ᶠ r : Option P.Region, (r.elim 2 P.euler -
      (Nat.card {_k : Unit // (none : Option P.Region) = r} : ℤ)) = _
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_option, natCard_const_eq,
      if_pos rfl]
    refine congrArg₂ (· + ·) (by norm_num) (Finset.sum_congr rfl fun r _ => ?_)
    rw [natCard_const_eq, if_neg (Option.some_ne_none r).symm]
    exact sub_zero _
  have hd : ∑ᶠ r, ((cupBeside T d).dots r : ℤ) = d + ∑ᶠ r, (P.dots r : ℤ) := by
    show ∑ᶠ r : Option P.Region, ((r.elim d P.dots : ℕ) : ℤ) = _
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_option]
    rfl
  rw [he, hd, hs]
  linarith

variable (R ω T) in
/-- With the shifts `1` and `-1` of the two copies delooping beside `T` has degree zero. -/
theorem deloopBesideIso_mem_ofDegree (b : Bool) :
    (deloopBesideIso R ω T).hom () b ∈ ofDegree R ω (if b then -1 else 1) (withCircle T) T ∧
      (deloopBesideIso R ω T).inv b () ∈ ofDegree R ω (if b then 1 else -1) T (withCircle T) :=
  ⟨Submodule.subset_span ⟨DisorientedCobordism.mk _,
      (degree_capBeside (if b then 1 else 0)).trans (by cases b <;> rfl), rfl⟩,
    Submodule.subset_span ⟨DisorientedCobordism.mk _,
      (degree_cupBeside (if b then 0 else 1)).trans (by cases b <;> rfl), rfl⟩⟩

end DisCob

end ClarkMorrisonWalker

end
