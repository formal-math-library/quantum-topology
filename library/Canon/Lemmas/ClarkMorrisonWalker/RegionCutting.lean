/-
Necks, pairs of dots and closed seams inside any disoriented surface.
-/
import Canon.Lemmas.ClarkMorrisonWalker.FreeSphere
import Canon.Lemmas.ClarkMorrisonWalker.NeckCut

/-!
# Cutting regions and removing closed seams

The local relations are moved into arbitrary surfaces: a tube joining two regions, or a region to
itself, is the sum of the two surfaces with one dot more; two dots on a region are zero.  Between
ends without marks a closed seam is removed by cutting a neck parallel to it on the side of its
fringe: the two terms carry `ω⁻¹` and a dot beyond the seam, or `ω` and a dot on the near region.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.addDot`: one dot more on a region.
* `ClarkMorrisonWalker.exists_neckCut`: a tube between two regions as a glued local picture.
* `ClarkMorrisonWalker.ofSurface_neck`: a tube between any two regions.
* `ClarkMorrisonWalker.ofSurface_addDot_eq_half`, `ofSurface_neck_half`: with two invertible a dot
  is half a handle, and neck cutting has its form with halved handles.
* `ClarkMorrisonWalker.ofSurface_eq_zero_of_two_le_dots`: two dots on a region.
* `ClarkMorrisonWalker.ofSurface_eq_handle`: a handle is two dots.
* `ClarkMorrisonWalker.ofSurface_removeSeam`: a closed seam removed.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open CategoryTheory Sum Function LocalPicture

variable {S T : DisorientedSmoothing}

namespace DisorientedSurface

variable (M : DisorientedSurface S T)

/-- The surface with one dot more on the region `a`. -/
def addDot (a : M.Region) : DisorientedSurface S T :=
  M.withDots fun r => M.dots r + if r = a then 1 else 0

/-- A surface between ends without marks, given by the regions at its circles and seam sides. -/
def ofClosedSeams [IsEmpty (EndMark S T)] {Z K : Type} [Finite Z] [Finite K]
    (regionOf : BoundaryPiece S T Z → K) (euler : K → ℤ) (dots : K → ℕ)
    (h : ∀ r, ∃ g : ℕ, euler r = 2 - 2 * (g : ℤ) - Nat.card {p // regionOf p = r}) :
    DisorientedSurface S T where
  Seam := Z
  Region := K
  seamOf := isEmptyElim
  regionOf := regionOf
  regionOf_step := by
    rintro p q (⟨x, -, -⟩ | ⟨x, -, -⟩)
    · exact isEmptyElim (α := EndMark S T) (inl (inl x.1))
    · exact isEmptyElim (α := EndMark S T) (inr (inl x.1))
  euler := euler
  dots := dots
  seam_ends _ := .inl fun m => isEmptyElim m
  exists_genus r := by
    obtain ⟨g, hg⟩ := h r
    exact ⟨g, by rw [natCard_boundaryCurve_of_isEmpty]; exact hg⟩

/-- The genus of a region between ends without marks. -/
theorem exists_genus_closedSeams [IsEmpty (EndMark S T)] (r : M.Region) :
    ∃ g : ℕ, M.euler r = 2 - 2 * (g : ℤ) - Nat.card {p // M.regionOf p = r} := by
  obtain ⟨g, hg⟩ := M.exists_genus r
  exact ⟨g, by rw [← natCard_boundaryCurve_of_isEmpty]; exact hg⟩

end DisorientedSurface

variable {R : Type} [CommRing R] {ω : Rˣ}

open DisorientedSurface

/-- A sum over one point. -/
theorem sum_ite_id {K A : Type} [Fintype K] [AddCommMonoid A] (g : K → A) (x : K) :
    (∑ y, if id y = x then g y else 0) = g x :=
  (Finset.sum_eq_single x (fun _ _ hy => if_neg hy) (by simp)).trans (if_pos rfl)

/-- A sum over the regions that keep their place beside a new one. -/
theorem sum_ite_some {K A : Type} [Fintype K] [AddCommMonoid A] (g : K → A) (o : Option K) :
    (∑ y, @ite A (some y = o) (Classical.propDecidable _) (g y) 0) = o.elim 0 g := by
  rcases o with _ | x
  · simp
  · simp

/-- One circle cut into a region is on that region alone. -/
theorem natCard_const_eq {K : Type} (a x : K) :
    (Nat.card {_k : Unit // a = x} : ℤ) = if a = x then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · simp [h]

/-- A sum over circles cut into the regions, read on the regions they go to. -/
theorem sum_ite_puncture {K K' : Type} [Fintype K] (ρ : Bool → K) (κ : K → K') (r : K') :
    (∑ x, if κ x = r then (Nat.card {k // ρ k = x} : ℤ) else 0) =
      (if κ (ρ true) = r then 1 else 0) + if κ (ρ false) = r then 1 else 0 := by
  have h : ∀ x, (Nat.card {k // ρ k = x} : ℤ) =
      (if ρ true = x then 1 else 0) + if ρ false = x then 1 else 0 := fun x => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_bool]
    push_cast
    rfl
  simp only [h, ite_add_zero, Finset.sum_add_distrib]
  congr 1 <;>
  · rw [Finset.sum_eq_single (_ : K) (fun x _ hx => ?_) (by simp), if_pos rfl]
    rw [if_neg hx.symm, ite_self]

/-- The discs on two circles, the first with a dot. -/
abbrev LocalPicture.dottedFirst :
    DisorientedSurface (DisorientedSmoothing.ofCircles Bool) DisorientedSmoothing.empty :=
  discPair.withDots fun r : Bool => if r then 1 else 0

/-- The discs on two circles, the second with a dot. -/
abbrev LocalPicture.dottedSecond :
    DisorientedSurface (DisorientedSmoothing.ofCircles Bool) DisorientedSmoothing.empty :=
  discPair.withDots fun r : Bool => if r then 0 else 1

/-- A surface with a tube from the region `a` to the region `b` is one surface with two more
circles at its upper end, closed by a tube; closed by two discs, one of them dotted, it has a dot
more on `a` or on `b`. -/
theorem exists_neckCut {X M : DisorientedSurface S T} [Fintype X.Region] (a b : X.Region)
    (eZ : X.Seam ≃ M.Seam) (hz : ∀ m, eZ (X.seamOf m) = M.seamOf m)
    (κ : X.Region → M.Region) (κ' : M.Region → X.Region) (hκκ' : ∀ r, κ (κ' r) = r)
    (hκ : ∀ p, κ (X.regionOf p) = M.regionOf (Sum.map id (Sum.map id (Prod.map eZ id)) p))
    (hab : κ a = κ b)
    (hfib : ∀ x, κ' (κ x) = x ∨ ((x = a ∨ x = b) ∧ (κ' (κ x) = a ∨ κ' (κ x) = b)))
    (heuler : ∀ r, M.euler r = (∑ x, if κ x = r then X.euler x else 0) - if κ a = r then 2 else 0)
    (hdots : ∀ r, M.dots r = ∑ x, if κ x = r then X.dots x else 0) :
    ∃ f : DisorientedSurface S (T.disjointUnion (DisorientedSmoothing.ofCircles Bool)),
      (f.comp (tube.insertPicture T)).IsHomeomorphic M ∧
      (f.comp (dottedFirst.insertPicture T)).IsHomeomorphic
        (X.addDot a) ∧
      (f.comp (dottedSecond.insertPicture T)).IsHomeomorphic
        (X.addDot b) := by
  let ρ : Bool → X.Region := fun k => if k then a else b
  let _ : IsEmpty tube.Seam := inferInstanceAs (IsEmpty PEmpty)
  let _ : Fintype tube.Region := (inferInstance : Fintype Unit)
  have htube : ((X.puncture ρ).comp (tube.insertPicture T)).IsHomeomorphic M := by
    refine X.puncture_comp_isHomeomorphic ρ tube eZ hz κ κ' (fun _ => κ a) hκκ' hκ
      (fun k => by cases k; exacts [hab, rfl]) (fun _ => ⟨true, rfl⟩) (fun x => ?_) (fun r => ?_)
      fun r => ?_
    · have e : Quot.mk ((X.puncture ρ).RegionJoined (tube.insertPicture T)) (inl a) =
          Quot.mk _ (inl b) :=
        (Quot.sound (.inl ⟨inr true, rfl, rfl⟩)).trans
          (Quot.sound (.inl ⟨inr false, rfl, rfl⟩)).symm
      rcases hfib x with h | ⟨hx | hx, h | h⟩
      · exact congrArg (fun y => Quot.mk _ (inl y)) h.symm
      · exact congrArg (fun y => Quot.mk _ (inl y)) (hx.trans h.symm)
      · rw [h, hx]; exact e
      · rw [h, hx]; exact e.symm
      · exact congrArg (fun y => Quot.mk _ (inl y)) (hx.trans h.symm)
    · rw [heuler r, show (∑ p, if κ a = r then tube.euler p else 0) = 0 from
        Finset.sum_eq_zero fun _ _ => ite_self 0, add_zero]
      rw [show (∑ x, if κ x = r then X.euler x - (Nat.card {k // ρ k = x} : ℤ) else 0) =
          (∑ x, if κ x = r then X.euler x else 0) -
            ∑ x, if κ x = r then (Nat.card {k // ρ k = x} : ℤ) else 0 from by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp,
        sum_ite_puncture ρ κ r]
      simp only [ρ, if_true, Bool.false_eq_true, if_false, ← hab]
      split_ifs <;> norm_num
    · rw [hdots r]
      simp [show ∀ p, tube.dots p = 0 from fun _ => rfl]
  have hdot : ∀ d : Bool → ℕ, ((X.puncture ρ).comp
      ((discPair.withDots d).insertPicture T)).IsHomeomorphic
        (X.withDots fun x => X.dots x + ∑ k, if ρ k = x then d k else 0) := fun d => by
    let _ : IsEmpty (discPair.withDots d).Seam := inferInstanceAs (IsEmpty PEmpty)
    let _ : Fintype (discPair.withDots d).Region := (inferInstance : Fintype Bool)
    refine X.puncture_comp_isHomeomorphic ρ _ (Equiv.refl _) (fun _ => rfl) id id ρ (fun _ => rfl)
      (fun p => by rcases p with c | c | z <;> rfl) (fun _ => rfl) (fun k => ⟨k, rfl⟩)
      (fun _ => rfl) (fun x => ?_) fun x => ?_
    · show X.euler x = _ + ∑ k : Bool, if ρ k = x then (1 : ℤ) else 0
      have h : (Nat.card {k // ρ k = x} : ℤ) = ∑ k : Bool, if ρ k = x then (1 : ℤ) else 0 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
        push_cast
        rfl
      refine Eq.trans ?_ (congrArg (· + _) (sum_ite_id (K := X.Region)
        (fun y => X.euler y - (Nat.card {k // ρ k = y} : ℤ)) x)).symm
      show X.euler x = X.euler x - _ + _
      rw [h]
      exact (sub_add_cancel _ _).symm
    · exact (congrArg (· + _) (sum_ite_id (K := X.Region) X.dots x)).symm
  refine ⟨_, htube, ?_, ?_⟩
  · convert hdot (fun k : Bool => if k then 1 else 0) using 2
    exact congrArg X.withDots (funext fun x => by simp [ρ, eq_comm])
  · convert hdot (fun k : Bool => if k then 0 else 1) using 2
    exact congrArg X.withDots (funext fun x => by simp [ρ, eq_comm])

/-- Surfaces closed by a tube are the sums of those closed by the discs. -/
theorem ofSurface_eq_add_of_tube {M Y Y' : DisorientedSurface S T}
    {f : DisorientedSurface S (T.disjointUnion (DisorientedSmoothing.ofCircles Bool))}
    (h : (f.comp (tube.insertPicture T)).IsHomeomorphic M)
    (hY : (f.comp (dottedFirst.insertPicture T)).IsHomeomorphic
      Y)
    (hY' : (f.comp (dottedSecond.insertPicture T)).IsHomeomorphic
      Y') :
    (DisCob.ofSurface M : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      DisCob.ofSurface Y + DisCob.ofSurface Y' := by
  rw [← SplitSlide.ofSurface_comp h, SplitSlide.tube_insertPicture_eq, Preadditive.comp_add,
    SplitSlide.ofSurface_comp hY, SplitSlide.ofSurface_comp hY']

/-- **Neck cutting inside a surface**: if the surface `M` is `X` with a tube from the region `a` to
the region `b`, it is the sum of `X` with a dot more on `a` and `X` with a dot more on `b`. -/
theorem ofSurface_neck {X M : DisorientedSurface S T} [Fintype X.Region] (a b : X.Region)
    (eZ : X.Seam ≃ M.Seam) (hz : ∀ m, eZ (X.seamOf m) = M.seamOf m)
    (κ : X.Region → M.Region) (κ' : M.Region → X.Region) (hκκ' : ∀ r, κ (κ' r) = r)
    (hκ : ∀ p, κ (X.regionOf p) = M.regionOf (Sum.map id (Sum.map id (Prod.map eZ id)) p))
    (hab : κ a = κ b)
    (hfib : ∀ x, κ' (κ x) = x ∨ ((x = a ∨ x = b) ∧ (κ' (κ x) = a ∨ κ' (κ x) = b)))
    (heuler : ∀ r, M.euler r = (∑ x, if κ x = r then X.euler x else 0) - if κ a = r then 2 else 0)
    (hdots : ∀ r, M.dots r = ∑ x, if κ x = r then X.dots x else 0) :
    (DisCob.ofSurface M : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      DisCob.ofSurface (X.addDot a) + DisCob.ofSurface (X.addDot b) := by
  obtain ⟨f, h, hA, hB⟩ := exists_neckCut a b eZ hz κ κ' hκκ' hκ hab hfib heuler hdots
  exact ofSurface_eq_add_of_tube h hA hB

/-- The surface with one handle more on the region `a`. -/
def addHandle (X : DisorientedSurface S T) (a : X.Region) : DisorientedSurface S T :=
  { X with
    euler := fun r => X.euler r - if r = a then 2 else 0
    exists_genus := fun r => by
      obtain ⟨g, hg⟩ := X.exists_genus r
      refine ⟨if r = a then g + 1 else g, ?_⟩
      rw [hg]
      split_ifs <;> push_cast <;> ring }

/-- A handle on a region of any surface is twice a dot on it. -/
theorem ofSurface_addHandle (X : DisorientedSurface S T) (a : X.Region) :
    (DisCob.ofSurface (addHandle X a) : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      DisCob.ofSurface (X.addDot a) + DisCob.ofSurface (X.addDot a) := by
  let _ : Fintype X.Region := Fintype.ofFinite _
  refine ofSurface_neck (X := X) (M := addHandle X a) a a (Equiv.refl _) (fun _ => rfl) id id
    (fun _ => rfl) (fun p => by rcases p with c | c | z <;> rfl) rfl (fun _ => .inl rfl)
    (fun r => ?_) fun r => (sum_ite_id X.dots r).symm
  refine Eq.trans ?_ (congrArg (· - _) (sum_ite_id X.euler r)).symm
  show X.euler r - (if r = a then (2 : ℤ) else 0) = X.euler r - if a = r then 2 else 0
  exact congrArg (X.euler r - ·) (ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl)

/-- With two invertible **a dot is half a handle**, in any surface. -/
theorem ofSurface_addDot_eq_half [Invertible (2 : R)] (X : DisorientedSurface S T) (a : X.Region) :
    (DisCob.ofSurface (X.addDot a) : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      ⅟(2 : R) • DisCob.ofSurface (addHandle X a) := by
  rw [ofSurface_addHandle, ← two_smul R, smul_smul, invOf_mul_self, one_smul]

/-- With two invertible a neck is half the sum of the two surfaces with a handle on one side. -/
theorem ofSurface_neck_half [Invertible (2 : R)] {X M : DisorientedSurface S T} [Fintype X.Region]
    (a b : X.Region) (eZ : X.Seam ≃ M.Seam) (hz : ∀ m, eZ (X.seamOf m) = M.seamOf m)
    (κ : X.Region → M.Region) (κ' : M.Region → X.Region) (hκκ' : ∀ r, κ (κ' r) = r)
    (hκ : ∀ p, κ (X.regionOf p) = M.regionOf (Sum.map id (Sum.map id (Prod.map eZ id)) p))
    (hab : κ a = κ b)
    (hfib : ∀ x, κ' (κ x) = x ∨ ((x = a ∨ x = b) ∧ (κ' (κ x) = a ∨ κ' (κ x) = b)))
    (heuler : ∀ r, M.euler r = (∑ x, if κ x = r then X.euler x else 0) - if κ a = r then 2 else 0)
    (hdots : ∀ r, M.dots r = ∑ x, if κ x = r then X.dots x else 0) :
    (DisCob.ofSurface M : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      ⅟(2 : R) • (DisCob.ofSurface (addHandle X a) + DisCob.ofSurface (addHandle X b)) := by
  rw [ofSurface_neck a b eZ hz κ κ' hκκ' hκ hab hfib heuler hdots, ofSurface_addDot_eq_half,
    ofSurface_addDot_eq_half, smul_add]

/-- **Two dots on a region are zero**, in any surface. -/
theorem ofSurface_eq_zero_of_two_le_dots (M : DisorientedSurface S T) (r₀ : M.Region)
    (h : 2 ≤ M.dots r₀) :
    (DisCob.ofSurface M : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) = 0 := by
  let X := M.withDots fun r => M.dots r - if r = r₀ then 2 else 0
  let ρ : Unit → X.Region := fun _ => r₀
  let P : DisorientedSurface (DisorientedSmoothing.ofCircles Unit) DisorientedSmoothing.empty :=
    disc.withDots fun _ => 2
  let _ : IsEmpty P.Seam := inferInstanceAs (IsEmpty PEmpty)
  let _ : Fintype P.Region := (inferInstance : Fintype Unit)
  have : Subsingleton P.Region := inferInstanceAs (Subsingleton Unit)
  let _ : Fintype X.Region := Fintype.ofFinite _
  have hh : ((X.puncture ρ).comp (P.insertPicture T)).IsHomeomorphic M := by
    refine X.puncture_comp_isHomeomorphic ρ P (Equiv.refl _) (fun _ => rfl) id id ρ (fun _ => rfl)
      (fun p => by rcases p with c | c | z <;> rfl) (fun _ => rfl) (fun k => ⟨k, rfl⟩)
      (fun _ => rfl) (fun x => ?_) fun x => ?_
    · have hn : (Nat.card {k // ρ k = x} : ℤ) = if r₀ = x then 1 else 0 := natCard_const_eq r₀ x
      refine Eq.trans ?_ (congrArg₂ (· + ·) (sum_ite_id (K := X.Region)
        (fun y => M.euler y - (Nat.card {k // ρ k = y} : ℤ)) x)
        (Fintype.sum_subsingleton _ ())).symm
      show M.euler x = M.euler x - _ + if r₀ = x then (1 : ℤ) else 0
      rw [hn]
      exact (sub_add_cancel _ _).symm
    · refine Eq.trans ?_ (congrArg₂ (· + ·) (sum_ite_id (K := X.Region) X.dots x)
        (Fintype.sum_subsingleton _ ())).symm
      show M.dots x = (M.dots x - if x = r₀ then 2 else 0) + if r₀ = x then 2 else 0
      by_cases hx : x = r₀
      · subst hx
        simp only [if_true]
        omega
      · simp [hx, Ne.symm hx]
  have hz : (DisCob.classFunctor R ω).map (glueRelation T
      (⟨_, Finsupp.single P 1⟩ : LocalCombination R)) = 0 := by
    rw [← Functor.map_zero (DisCob.classFunctor R ω)]
    apply CategoryTheory.Quotient.sound
    show _ - 0 ∈ _
    rw [sub_zero]
    exact Submodule.subset_span ⟨_, show (⟨_, Finsupp.single P 1⟩ : LocalCombination R) ∈
      localRelations R ω by simp [localRelations, P], T, 𝟙 _, 𝟙 _, by simp⟩
  rw [show glueRelation T (⟨_, Finsupp.single P 1⟩ : LocalCombination R) =
    Finsupp.single (DisorientedCobordism.mk (P.insertPicture T)) 1 from
      Finsupp.mapDomain_single] at hz
  rw [← SplitSlide.ofSurface_comp hh,
    show (DisCob.ofSurface (P.insertPicture T) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of T) = 0
      from hz, Limits.comp_zero]

section closedSeams

variable [IsEmpty (EndMark S T)] (M : DisorientedSurface S T)

/-- The surface with the region `r₀` of one handle fewer. -/
def lessHandle (r₀ : M.Region)
    (hg : M.euler r₀ + Nat.card {p // M.regionOf p = r₀} < 2) : DisorientedSurface S T :=
  ofClosedSeams M.regionOf (fun r => M.euler r + if r = r₀ then 2 else 0) M.dots fun r => by
    obtain ⟨g, hr⟩ := M.exists_genus_closedSeams r
    by_cases h : r = r₀
    · subst h
      refine ⟨g - 1, ?_⟩
      rw [if_pos rfl]
      have : 1 ≤ g := by omega
      push_cast [this]
      omega
    · exact ⟨g, by rw [if_neg h, add_zero]; exact hr⟩

/-- **A handle is two dots**, in any surface between ends without marks. -/
theorem ofSurface_eq_handle (r₀ : M.Region)
    (hg : M.euler r₀ + Nat.card {p // M.regionOf p = r₀} < 2) :
    (DisCob.ofSurface M : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      DisCob.ofSurface ((lessHandle M r₀ hg).addDot r₀) +
        DisCob.ofSurface ((lessHandle M r₀ hg).addDot r₀) := by
  let _ : Fintype (lessHandle M r₀ hg).Region := Fintype.ofFinite _
  refine ofSurface_neck (X := lessHandle M r₀ hg) r₀ r₀ (Equiv.refl _) (fun m => isEmptyElim m) id
    id (fun _ => rfl) (fun p => by rcases p with c | c | z <;> rfl) rfl (fun _ => .inl rfl)
    (fun r => ?_) fun r => ?_
  · refine Eq.trans ?_ (congrArg (· - _) (sum_ite_id (lessHandle M r₀ hg).euler r)).symm
    show M.euler r = (M.euler r + if r = r₀ then 2 else 0) - if r₀ = r then 2 else 0
    simp only [eq_comm (a := r₀)]
    exact (add_sub_cancel_right _ _).symm
  · exact (sum_ite_id (lessHandle M r₀ hg).dots r).symm

variable (z : M.Seam)

/-- The region on the fringe side of a seam. -/
abbrev fringeSide : M.Region := M.regionOf (inr (inr (z, true)))

/-- The region on the side of a seam away from its fringe. -/
abbrev backSide : M.Region := M.regionOf (inr (inr (z, false)))

/-- The region at a piece of boundary after a neck is cut parallel to the seam `z`. -/
def cutRegionAt (p : BoundaryPiece S T M.Seam) : Option M.Region :=
  if p = inr (inr (z, true)) then none else some (M.regionOf p)

/-- The surface cut parallel to the seam `z` on the side of its fringe: the new region `none` is a
disc bounded by that side. -/
def cutAlong : DisorientedSurface S T :=
  ofClosedSeams (cutRegionAt M z)
    (fun r => r.elim 1 fun r => M.euler r + if r = fringeSide M z then 1 else 0)
    (fun r => r.elim 0 M.dots) fun r => by
    rcases r with _ | r
    · refine ⟨0, ?_⟩
      rw [Nat.card_eq_one_iff_exists.2 ⟨⟨inr (inr (z, true)), if_pos rfl⟩, ?_⟩]
      · norm_num
      · rintro ⟨p, hp⟩
        by_contra hne
        rw [cutRegionAt, if_neg fun e => hne (Subtype.ext e)] at hp
        simp at hp
    · obtain ⟨g, hg⟩ := M.exists_genus_closedSeams r
      refine ⟨g, ?_⟩
      let _ : Fintype (BoundaryPiece S T M.Seam) := Fintype.ofFinite _
      have hc : (Nat.card {p // cutRegionAt M z p = some r} : ℤ) =
          Nat.card {p // M.regionOf p = r} - if r = fringeSide M z then 1 else 0 := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
          Fintype.card_subtype]
        by_cases hr : r = fringeSide M z
        · rw [if_pos hr, show (Finset.univ.filter fun p => cutRegionAt M z p = some r) =
              (Finset.univ.filter fun p => M.regionOf p = r).erase (inr (inr (z, true))) from ?_,
            Finset.card_erase_of_mem (by simp [hr])]
          · have : 0 < (Finset.univ.filter fun p => M.regionOf p = r).card :=
              Finset.card_pos.2 ⟨inr (inr (z, true)), by simp [hr]⟩
            omega
          · ext p
            by_cases hp : p = inr (inr (z, true)) <;> simp [cutRegionAt, hp]
        · rw [if_neg hr, sub_zero]
          congr 2
          ext p
          by_cases hp : p = inr (inr (z, true))
          · subst hp
            simp [cutRegionAt, Ne.symm hr]
          · simp [cutRegionAt, hp]
      show M.euler r + _ = _
      rw [hc, hg]
      ring

/-- The piece of boundary of a surface without the seam `z`, in the surface. -/
def keptPiece : BoundaryPiece S T {w : M.Seam // w ≠ z} → BoundaryPiece S T M.Seam :=
  Sum.map id (Sum.map id (Prod.map Subtype.val id))

/-- The surface without the closed seam `z`, with the disc that would close each of its two
sides. -/
def removeSeam : DisorientedSurface S T :=
  ofClosedSeams (fun p => M.regionOf (keptPiece M z p))
    (fun r => M.euler r + (if r = fringeSide M z then 1 else 0) +
      if r = backSide M z then 1 else 0) M.dots fun r => by
    obtain ⟨g, hg⟩ := M.exists_genus_closedSeams r
    refine ⟨g, ?_⟩
    let e : {p : BoundaryPiece S T {w : M.Seam // w ≠ z} // M.regionOf (keptPiece M z p) = r} ⊕
        {b : Bool // M.regionOf (inr (inr (z, b))) = r} ≃ {p // M.regionOf p = r} :=
      { toFun := Sum.elim (fun p => ⟨keptPiece M z p.1, p.2⟩)
          fun b => ⟨inr (inr (z, b.1)), b.2⟩
        invFun := fun p => match p with
          | ⟨inl c, h⟩ => inl ⟨inl c, h⟩
          | ⟨inr (inl c), h⟩ => inl ⟨inr (inl c), h⟩
          | ⟨inr (inr (w, b)), h⟩ =>
            if hw : w = z then inr ⟨b, by rw [← hw]; exact h⟩
            else inl ⟨inr (inr (⟨w, hw⟩, b)), h⟩
        left_inv := by
          rintro (⟨c | c | ⟨⟨w, hw⟩, b⟩, h⟩ | ⟨b, h⟩)
          exacts [rfl, rfl, dif_neg hw, dif_pos rfl]
        right_inv := by
          rintro ⟨c | c | ⟨w, b⟩, h⟩
          · rfl
          · rfl
          · dsimp only
            split_ifs with hw
            · subst hw; rfl
            · rfl }
    have hc := Nat.card_congr e
    rw [Nat.card_sum] at hc
    have hb : (Nat.card {b : Bool // M.regionOf (inr (inr (z, b))) = r} : ℤ) =
        (if r = fringeSide M z then 1 else 0) + if r = backSide M z then 1 else 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_bool]
      push_cast
      simp [eq_comm, fringeSide, backSide]
    rw [hg, ← hc]
    push_cast
    rw [hb]
    ring

/-- A seam around a small disc glued into the surface without the seam gives the cut surface. -/
theorem removeSeam_comp_seamDisc (f : M.Region → ℕ) (d : Bool → ℕ) :
    ((((removeSeam M z).withDots f).puncture fun _ : Unit => backSide M z).comp
      (((seamDisc true).withDots d).insertPicture T)).IsHomeomorphic
      ((cutAlong M z).withDots fun r => r.elim (d true)
        fun r => f r + if r = backSide M z then d false else 0) := by
  let X := (removeSeam M z).withDots f
  let N := (cutAlong M z).withDots fun r => r.elim (d true)
    fun r => f r + if r = backSide M z then d false else 0
  let ρ : Unit → X.Region := fun _ => backSide M z
  let P := (seamDisc true).withDots d
  let _ : Fintype X.Region := Fintype.ofFinite _
  let _ : Fintype P.Region := (inferInstance : Fintype Bool)
  let φ' : N.Seam → X.Seam ⊕ P.Seam := fun w =>
    if h : w = z then inr () else inl ⟨w, h⟩
  let π : P.Region → N.Region := fun b => bif b then none else some (backSide M z)
  let κ' : N.Region → X.Region ⊕ P.Region := fun r => r.elim (inr true) inl
  refine X.puncture_comp_picture ρ P Subtype.val (fun _ => z) φ' some π κ' ?_ ?_
    (fun m => isEmptyElim m) ?_ ?_ (fun _ => rfl) ?_ ?_ (fun r => ?_) fun r => ?_
  · intro w
    simp only [φ']
    split_ifs with h
    exacts [h.symm, rfl]
  · rintro (⟨w, hw⟩ | u)
    exacts [dif_neg hw, dif_pos rfl]
  · rintro (_ | r) <;> rfl
  · rintro (c | c | ⟨⟨w, hw⟩, b⟩)
    · exact (show cutRegionAt M z (inl c) = some _ from if_neg inl_ne_inr).symm
    · exact (show cutRegionAt M z (inr (inl c)) = some _ from
        if_neg fun e => inl_ne_inr (inr.inj e)).symm
    · exact (show cutRegionAt M z (inr (inr (w, b))) = some _ from
        if_neg fun e => hw (congrArg Prod.fst (inr.inj (inr.inj e)))).symm
  · rintro u (_ | _)
    · exact (if_neg fun e => Bool.false_ne_true (congrArg Prod.snd (inr.inj (inr.inj e)))).symm
    · exact (if_pos rfl).symm
  · rintro (x | (_ | _))
    · rfl
    · exact (Quot.sound (.inl ⟨inr (), rfl, rfl⟩)).symm
    · rfl
  · refine Eq.trans ?_ (congrArg₂ (· + ·) (sum_ite_some (K := X.Region)
      (fun x => X.euler x - (Nat.card {k // ρ k = x} : ℤ)) r)
      (Fintype.sum_bool fun p : Bool => if π p = r then P.euler p else 0)).symm
    rcases r with _ | r
    · rw [if_pos (show π true = none from rfl),
        if_neg (show ¬π false = none from Option.some_ne_none (backSide M z))]
      rfl
    · have hn : (Nat.card {k // ρ k = r} : ℤ) = if backSide M z = r then 1 else 0 :=
        natCard_const_eq (backSide M z) r
      rw [if_neg (show ¬π true = some r from (Option.some_ne_none r).symm)]
      show M.euler r + (if r = fringeSide M z then 1 else 0) =
        M.euler r + (if r = fringeSide M z then 1 else 0) + (if r = backSide M z then 1 else 0) -
          (Nat.card {k // ρ k = r} : ℤ) + (0 + if π false = some r then (0 : ℤ) else 0)
      rw [hn, ite_self, add_zero, add_zero]
      simp only [eq_comm (a := backSide M z)]
      exact (add_sub_cancel_right _ _).symm
  · refine Eq.trans ?_ (congrArg₂ (· + ·) (sum_ite_some (K := X.Region) f r)
      (Fintype.sum_bool fun p : Bool => if π p = r then d p else 0)).symm
    rcases r with _ | r
    · rw [if_pos (show π true = none from rfl),
        if_neg (show ¬π false = none from Option.some_ne_none (backSide M z))]
      exact (zero_add _).symm
    · rw [if_neg (show ¬π true = some r from (Option.some_ne_none r).symm), zero_add]
      show f r + (if r = backSide M z then d false else 0) = f r + _
      refine congrArg (f r + ·) ?_
      refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      exact ⟨fun h => congrArg some h.symm, fun h => (Option.some.inj h).symm⟩

/-- A small seam around a disc without dots is `ω`. -/
theorem ofSurface_cutAlong (f : M.Region → ℕ) :
    (DisCob.ofSurface ((cutAlong M z).withDots fun r => r.elim 0 f) :
        (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      (ω : R) • DisCob.ofSurface ((removeSeam M z).withDots f) := by
  let X := (removeSeam M z).withDots f
  let _ : IsEmpty disc.Seam := inferInstanceAs (IsEmpty PEmpty)
  let _ : Fintype disc.Region := (inferInstance : Fintype Unit)
  let _ : Fintype X.Region := Fintype.ofFinite _
  have hd : ((X.puncture fun _ : Unit => backSide M z).comp
      (disc.insertPicture T)).IsHomeomorphic X := by
    refine X.puncture_comp_isHomeomorphic _ disc (Equiv.refl _) (fun _ => rfl) id id
      (fun _ => backSide M z) (fun _ => rfl)
      (fun p => by rcases p with c | c | w <;> rfl) (fun _ => rfl) (fun k => ⟨k, rfl⟩)
      (fun _ => rfl) (fun x => ?_) fun x => ?_
    · have hn : (Nat.card {_k : Unit // backSide M z = x} : ℤ) =
          if backSide M z = x then 1 else 0 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
        push_cast
        simp
      show X.euler x = _ + ∑ _k : Unit, if backSide M z = x then 1 else 0
      simp only [id_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fintype.sum_unique]
      erw [hn]
      exact (sub_add_cancel _ _).symm
    · show f x = _ + ∑ _k : Unit, if backSide M z = x then 0 else 0
      simp only [id_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fintype.sum_unique, ite_self,
        add_zero]
      rfl
  have hs := removeSeam_comp_seamDisc M z f fun _ => 0
  simp only [ite_self, add_zero] at hs
  rw [← SplitSlide.ofSurface_comp hs]
  erw [SplitSlide.ofSurface_insertPicture_eq (Q := disc) (a := (ω : R))
    (.inr (.inr (.inr (.inr (.inl rfl)))))]
  rw [Linear.comp_smul]
  erw [SplitSlide.ofSurface_comp hd]

/-- **A closed seam removed**: cutting a neck parallel to it on the side of the fringe leaves the
surface without the seam, once with `ω⁻¹` and a dot beyond the seam and once with `ω` and a dot on
the side of the fringe. -/
theorem ofSurface_removeSeam :
    (DisCob.ofSurface M : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      ((ω⁻¹ : Rˣ) : R) • DisCob.ofSurface ((removeSeam M z).addDot (backSide M z)) +
        (ω : R) • DisCob.ofSurface ((removeSeam M z).addDot (fringeSide M z)) := by
  let X := cutAlong M z
  let _ : Fintype M.Region := Fintype.ofFinite _
  let _ : Fintype X.Region := (inferInstance : Fintype (Option M.Region))
  have hsum : ∀ {α : Type} [AddCommMonoid α] (g : Option M.Region → α) (r : M.Region),
      (∑ x : Option M.Region, if x.getD (fringeSide M z) = r then g x else 0) =
        (if fringeSide M z = r then g none else 0) + g (some r) := by
    intro α _ g r
    rw [Fintype.sum_option]
    simp
  have hneck : (DisCob.ofSurface M : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      DisCob.ofSurface (X.addDot none) + DisCob.ofSurface (X.addDot (some (fringeSide M z))) := by
    refine ofSurface_neck (X := X) none (some (fringeSide M z)) (Equiv.refl _)
      (fun m => isEmptyElim m) (fun r => r.getD (fringeSide M z)) some (fun _ => rfl) (fun p => ?_)
      rfl ?_ (fun r => ?_) fun r => ?_
    · show (cutRegionAt M z p).getD _ = _
      refine Eq.trans ?_ (congrArg M.regionOf
        (show p = Sum.map id (Sum.map id (Prod.map id id)) p by rcases p with c | c | w <;> rfl))
      unfold cutRegionAt
      split_ifs with h
      · rw [h]; rfl
      · rfl
    · rintro (_ | r)
      exacts [.inr ⟨.inl rfl, .inr rfl⟩, .inl rfl]
    · refine Eq.trans ?_ (congrArg (· - _) (hsum X.euler r)).symm
      show M.euler r = (if fringeSide M z = r then (1 : ℤ) else 0) +
        (M.euler r + if r = fringeSide M z then 1 else 0) - if fringeSide M z = r then 2 else 0
      simp only [eq_comm (a := fringeSide M z)]
      split_ifs <;> ring
    · refine Eq.trans ?_ (hsum X.dots r).symm
      show M.dots r = (if fringeSide M z = r then 0 else 0) + M.dots r
      simp
  have hnear : X.addDot (some (fringeSide M z)) = (cutAlong M z).withDots fun r =>
      r.elim 0 ((removeSeam M z).addDot (fringeSide M z)).dots := by
    refine congrArg (cutAlong M z).withDots (funext fun r => ?_)
    rcases r with _ | r
    · exact congrArg (0 + ·) (if_neg (Option.some_ne_none _).symm)
    · refine congrArg (M.dots r + ·) (ite_congr (propext ⟨fun h => Option.some.inj h, fun h =>
        congrArg some h⟩) (fun _ => rfl) fun _ => rfl)
  have hfar : (DisCob.ofSurface (X.addDot none) : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      (((ω⁻¹ : Rˣ) : R) ^ 2) • DisCob.ofSurface ((cutAlong M z).withDots fun r =>
        r.elim 0 ((removeSeam M z).addDot (backSide M z)).dots) := by
    have h1 : X.addDot none = (cutAlong M z).withDots fun r => r.elim 1
        fun r => M.dots r + if r = backSide M z then 0 else 0 := by
      refine congrArg (cutAlong M z).withDots (funext fun r => ?_)
      rcases r with _ | r
      · exact congrArg (0 + ·) (if_pos rfl)
      · exact congrArg (M.dots r + ·)
          ((if_neg (Option.some_ne_none _)).trans (ite_self 0).symm)
    have h2 := removeSeam_comp_seamDisc M z M.dots fun b => if b then 1 else 0
    have h3 := removeSeam_comp_seamDisc M z M.dots fun b => if b then 0 else 1
    simp only [if_true, Bool.false_eq_true, if_false] at h2 h3
    rw [h1, ← SplitSlide.ofSurface_comp h2]
    erw [SplitSlide.ofSurface_insertPicture_eq
      (Q := (seamDisc true).withDots fun b : Bool => if b then 0 else 1)
      (a := ((ω⁻¹ : Rˣ) : R) ^ 2) (by simp [localRelations])]
    rw [Linear.comp_smul]
    erw [SplitSlide.ofSurface_comp h3]
    rfl
  rw [hneck, hnear, hfar]
  refine congrArg₂ (· + ·) ?_ (ofSurface_cutAlong (R := R) (ω := ω) M z _)
  refine (congrArg (((ω⁻¹ : Rˣ) : R) ^ 2 • ·)
    (ofSurface_cutAlong (R := R) (ω := ω) M z _)).trans ((smul_smul _ _ _).trans ?_)
  refine congrArg (· • _) ?_
  rw [pow_two, mul_assoc, Units.inv_mul, mul_one]

end closedSeams

end ClarkMorrisonWalker

end
