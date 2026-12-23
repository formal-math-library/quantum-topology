/-
Surfaces between smoothings of circles are told apart by closing them with dotted discs.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ClosedValue

/-!
# Closing with dotted discs

A surface between two smoothings without marks is closed by discs with dots on all circles.  The
product, closed by discs with one dot on each pair, has value one; a surface that has two circles
with a dot each on one region has value zero, and so is not the identity.

## Main results

* `ClarkMorrisonWalker.DisCob.ofSurface_ne_id`.
-/

namespace ClarkMorrisonWalker

open CategoryTheory Sum

namespace DottedDiscs

variable {S : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink] [Finite S.Circle]

instance : IsEmpty (EndMark DisorientedSmoothing.empty S) :=
  ⟨fun m => m.elim (Sum.elim PEmpty.elim PEmpty.elim) (Sum.elim isEmptyElim isEmptyElim)⟩

instance : IsEmpty (EndMark S DisorientedSmoothing.empty) :=
  ⟨fun m => m.elim (Sum.elim isEmptyElim isEmptyElim) (Sum.elim PEmpty.elim PEmpty.elim)⟩

/-- A disc with dots over each circle, from nothing. -/
noncomputable def cups (d : S.Circle → ℕ) : DisorientedSurface DisorientedSmoothing.empty S where
  Seam := PEmpty
  Region := S.Circle
  seamOf := fun m => isEmptyElim (α := EndMark DisorientedSmoothing.empty S) m
  regionOf := Sum.elim PEmpty.elim (Sum.elim id fun z => z.1.elim)
  regionOf_step p q h := by
    rcases h with ⟨x, -, -⟩ | ⟨x, -, -⟩
    · exact x.1.elim
    · exact isEmptyElim x.1
  euler _ := 1
  dots := d
  seam_ends z := z.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    rw [DisorientedSurface.natCard_boundaryCurve_of_isEmpty,
      Nat.card_eq_one_iff_exists.2 ⟨⟨inr (inl r), rfl⟩, ?_⟩]
    · norm_num
    · rintro ⟨p | p | ⟨z, -⟩, h⟩
      · exact p.elim
      · exact Subtype.ext (congrArg (fun c => inr (inl c)) h)
      · exact z.elim

/-- A disc with dots under each circle, to nothing. -/
noncomputable def caps (d : S.Circle → ℕ) : DisorientedSurface S DisorientedSmoothing.empty where
  Seam := PEmpty
  Region := S.Circle
  seamOf := fun m => isEmptyElim (α := EndMark S DisorientedSmoothing.empty) m
  regionOf := Sum.elim id (Sum.elim PEmpty.elim fun z => z.1.elim)
  regionOf_step p q h := by
    rcases h with ⟨x, -, -⟩ | ⟨x, -, -⟩
    · exact isEmptyElim x.1
    · exact x.1.elim
  euler _ := 1
  dots := d
  seam_ends z := z.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    rw [DisorientedSurface.natCard_boundaryCurve_of_isEmpty,
      Nat.card_eq_one_iff_exists.2 ⟨⟨inl r, rfl⟩, ?_⟩]
    · norm_num
    · rintro ⟨p | p | ⟨z, -⟩, h⟩
      · exact Subtype.ext (congrArg inl h)
      · exact p.elim
      · exact z.elim

/-- A surface closed by discs with the given dots. -/
noncomputable def closing (d d' : S.Circle → ℕ) (Y : DisorientedSurface S S) :
    DisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty :=
  ((DisorientedCobordism.mk (cups d)).comp (DisorientedCobordism.mk Y)).comp
    (DisorientedCobordism.mk (caps d'))

variable (d d' : S.Circle → ℕ)

/-- The product closed by discs with one dot on each pair has value one. -/
theorem value_product (h : ∀ c, d c + d' c = 1) :
    ClosedValue.cobordismValue (closing d d' (DisorientedSurface.product S)) = 1 := by
  classical
  let B := (cups d)
  let P := DisorientedSurface.product S
  let L := (caps d')
  let Z := (B.comp P).comp L
  let lowRead : B.Region ⊕ P.Region → S.Circle :=
    Sum.elim id (Sum.elim id fun x => isEmptyElim x.1)
  have hlow : ∀ x y, B.RegionJoined P x y → lowRead x = lowRead y := by
    rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, -, -⟩)
    · rfl
    · exact isEmptyElim (α := EndMark DisorientedSmoothing.empty S) (inr m)
  let read : (B.comp P).Region ⊕ L.Region → S.Circle := Sum.elim (Quot.lift lowRead hlow) id
  have hread : ∀ x y, (B.comp P).RegionJoined L x y → read x = read y := by
    rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, -, -⟩)
    · rfl
    · exact isEmptyElim (α := EndMark DisorientedSmoothing.empty S) (inr m)
  let toCircle : Z.Component → S.Circle := Quot.lift (Quot.lift read hread) (by
    rintro _ _ ⟨z, -, -⟩
    induction z using Quot.ind with
    | mk z =>
      rcases z with z | z
      · induction z using Quot.ind with
        | mk z =>
          rcases z with z | z
          · exact z.elim
          · exact z.elim isEmptyElim isEmptyElim
      · exact z.elim)
  have hmid : ∀ c, (Quot.mk _ (inl (Quot.mk _ (inr (inl c)))) : Z.Region) = Quot.mk _ (inr c) :=
    fun c => Quot.sound (.inl ⟨c, rfl, rfl⟩)
  have hinv : ∀ r : Z.Region, r = Quot.mk _ (inr (Quot.lift read hread r)) := Quot.ind fun x => by
    rcases x with x | x
    · induction x using Quot.ind with
      | mk x =>
        rcases x with x | x | x
        · refine Eq.trans ?_ (hmid x)
          exact congrArg (fun y => Quot.mk _ (inl y)) (Quot.sound (.inl ⟨x, rfl, rfl⟩))
        · exact hmid x
        · exact isEmptyElim x.1
    · rfl
  let e : Z.Component ≃ S.Circle :=
    ⟨toCircle, fun c => Z.compOf (Quot.mk _ (inr c)),
      fun k => Quot.inductionOn k fun r => congrArg Z.compOf (hinv r).symm, fun _ => rfl⟩
  have := Fintype.ofFinite S.Circle
  have hdots : ∀ k, Z.dotsOn k = d (e k) + d' (e k) := fun k => by
    refine (DisorientedSurface.fiberSum_fiberSum (Sum.elim (B.comp P).dots L.dots) (Quot.mk _)
      Z.compOf k).trans ?_
    rw [DisorientedSurface.fiberSum_elim]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine (DisorientedSurface.fiberSum_fiberSum (Sum.elim B.dots P.dots) (Quot.mk _) _ k).trans ?_
      rw [DisorientedSurface.fiberSum_elim]
      refine (congrArg₂ (· + ·) ?_ (finsum_eq_zero_of_forall_eq_zero fun r => ?_)).trans
        (add_zero _)
      · refine (finsum_eq_single _ (e k) fun c hc => if_neg fun hk => hc ?_).trans (if_pos ?_)
        · rw [← hk]; rfl
        · refine e.injective ?_; rfl
      · split <;> rfl
    · refine (finsum_eq_single _ (e k) fun c hc => if_neg fun hk => hc ?_).trans (if_pos ?_)
      · rw [← hk]; rfl
      · exact e.injective rfl
  refine if_pos ⟨?_, fun k => (hdots k).trans (h _)⟩
  show Z.eulerChar = 2 * (Nat.card Z.Component : ℤ)
  rw [Nat.card_congr e, DisorientedSurface.eulerChar_comp, DisorientedSurface.eulerChar_comp,
    DisorientedSurface.eulerChar_product, DisorientedSurface.eulerChar, DisorientedSurface.eulerChar,
    DisorientedSurface.natCard_entry, DisorientedSurface.natCard_entry]
  show ∑ᶠ _r : S.Circle, (1 : ℤ) - ((Nat.card PEmpty + Nat.card S.Source : ℕ) : ℤ) + 0 +
    (∑ᶠ _r : S.Circle, (1 : ℤ) - ((Nat.card S.Sink + Nat.card PEmpty : ℕ) : ℤ)) = _
  simp [finsum_eq_sum_of_fintype, two_mul]

/-- A surface that gathers two dots on the region between two circles has value zero. -/
theorem value_eq_zero (Y : DisorientedSurface S S) (c t : S.Circle)
    (hY : Y.regionOf (inl c) = Y.regionOf (inr (inl t))) (h : 2 ≤ d c + Y.dots (Y.regionOf (inl c)) + d' t) :
    ClosedValue.cobordismValue (closing d d' Y) = 0 := by
  classical
  let B := (cups d)
  let L := (caps d')
  let Z := (B.comp Y).comp L
  have hsame : (Quot.mk _ (inl (Quot.mk _ (inl c))) : Z.Region) = Quot.mk _ (inr t) := by
    refine Eq.trans ?_ (Quot.sound (.inl ⟨t, rfl, rfl⟩))
    refine congrArg (fun y => Quot.mk _ (inl y)) ?_
    show Quot.mk (B.RegionJoined Y) (inl c) =
      Quot.mk _ (inr (Y.regionOf (inr (inl t))))
    rw [← hY]
    exact Quot.sound (.inl ⟨c, rfl, rfl⟩)
  refine if_neg fun hw => ?_
  have hk : Z.dotsOn (Z.compOf (Quot.mk _ (inr t))) = 1 := hw.2 _
  have := Fintype.ofFinite S.Circle
  have hle : d c + Y.dots (Y.regionOf (inl c)) + d' t ≤ Z.dotsOn (Z.compOf (Quot.mk _ (inr t))) := by
    refine le_of_le_of_eq ?_ (DisorientedSurface.fiberSum_fiberSum
      (Sum.elim (B.comp Y).dots L.dots) (Quot.mk _) Z.compOf _).symm
    rw [DisorientedSurface.fiberSum_elim]
    refine Nat.add_le_add ?_ ?_
    · refine le_of_le_of_eq ?_ (DisorientedSurface.fiberSum_fiberSum
        (Sum.elim B.dots Y.dots) (Quot.mk _) _ _).symm
      rw [DisorientedSurface.fiberSum_elim]
      refine Nat.add_le_add ?_ ?_
      · refine le_of_le_of_eq ?_ (finsum_eq_sum_of_fintype (α := S.Circle) _).symm
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))
        exact (if_pos (congrArg Z.compOf hsame)).ge
      · refine le_trans ?_ (single_le_finsum (Y.regionOf (inl c)) (Set.toFinite _) fun _ => Nat.zero_le _)
        refine (if_pos (congrArg Z.compOf (Eq.trans ?_ hsame))).ge
        exact congrArg (fun y => Quot.mk _ (inl y)) (Quot.sound (.inl ⟨c, rfl, rfl⟩)).symm
    · refine le_of_le_of_eq ?_ (finsum_eq_sum_of_fintype (α := S.Circle) _).symm
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
      exact (if_pos rfl).ge
  omega

end DottedDiscs

namespace DisCob

open ClosedValue

variable {R : Type} [CommRing R] [Algebra R (ZMod 2)] (ω : Rˣ)

/-- Closed cobordisms with one class have one value. -/
theorem cobordismValue_eq_of_eq
    {f g : DisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty}
    (h : (ofCobordism f : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = ofCobordism g) :
    cobordismValue f = cobordismValue g := by
  let s₁ : Free.of R DisorientedSmoothing.empty ⟶
      Free.of R DisorientedSmoothing.empty := Finsupp.single f 1
  let s₂ : Free.of R DisorientedSmoothing.empty ⟶
      Free.of R DisorientedSmoothing.empty := Finsupp.single g 1
  have h1 : combinationValue (s₁ - s₂) = 0 := combinationValue_eq_zero (ω := ω)
    ((CategoryTheory.Quotient.functor_map_eq_iff (relationRel ω) s₁ s₂).1 h)
  rw [map_sub, sub_eq_zero] at h1
  have hs : ∀ f, combinationValue (R := R) (ClosedValue.hom (Finsupp.single f 1)) =
      cobordismValue f :=
    fun f => (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  exact (hs f).symm.trans (h1.trans (hs g))

open DottedDiscs in
/-- A surface on which a circle of the lower end shares a region with another circle of the upper
end is not the identity. -/
theorem ofSurface_ne_id {S : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink]
    [Finite S.Circle] (Y : DisorientedSurface S S) {c t : S.Circle} (hne : c ≠ t)
    (hY : Y.regionOf (inl c) = Y.regionOf (inr (inl t))) :
    (ofSurface Y : (of S : DisCob R ω) ⟶ of S) ≠ 𝟙 _ := by
  classical
  intro h
  rw [← ofSurface_product] at h
  let d : S.Circle → ℕ := fun x => if x = c then 1 else 0
  let d' : S.Circle → ℕ := fun x => if x = c then 0 else 1
  have h2 : (ofCobordism (closing d d' Y) : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) =
      ofCobordism (closing d d' (DisorientedSurface.product S)) := by
    rw [closing, closing, ← ofCobordism_comp, ← ofCobordism_comp, ← ofCobordism_comp,
      ← ofCobordism_comp]
    exact congrArg (fun x => (_ ≫ x) ≫ _) h
  have h3 := cobordismValue_eq_of_eq ω h2
  rw [value_product d d' fun x => by simp only [d, d']; split <;> rfl,
    value_eq_zero d d' Y c t hY (by simp only [d, d', if_pos rfl, if_neg hne.symm]; omega)] at h3
  exact zero_ne_one h3

open DottedDiscs in
/-- A surface with a dot on the region between a circle and its copy is not the identity. -/
theorem ofSurface_ne_id_of_dot {S : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink]
    [Finite S.Circle] (Y : DisorientedSurface S S) (c : S.Circle)
    (hY : Y.regionOf (inl c) = Y.regionOf (inr (inl c))) (hd : Y.dots (Y.regionOf (inl c)) ≠ 0) :
    (ofSurface Y : (of S : DisCob R ω) ⟶ of S) ≠ 𝟙 _ := by
  intro h
  rw [← ofSurface_product] at h
  have h2 : (ofCobordism (closing (fun _ => 1) (fun _ => 0) Y) :
      (of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) =
      ofCobordism (closing (fun _ => 1) (fun _ => 0) (DisorientedSurface.product S)) := by
    rw [closing, closing, ← ofCobordism_comp, ← ofCobordism_comp, ← ofCobordism_comp,
      ← ofCobordism_comp]
    exact congrArg (fun x => (_ ≫ x) ≫ _) h
  have h3 := cobordismValue_eq_of_eq ω h2
  rw [value_product _ _ fun _ => rfl, value_eq_zero _ _ Y c c hY (by omega)] at h3
  exact zero_ne_one h3

end DisCob

end ClarkMorrisonWalker
