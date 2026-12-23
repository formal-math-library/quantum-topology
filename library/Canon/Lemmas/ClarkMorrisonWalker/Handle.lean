/-
Handles on surfaces without seams: a handle is two dots.
-/
import Canon.Lemmas.ClarkMorrisonWalker.EmptyObject
import Canon.Lemmas.ClarkMorrisonWalker.SplitSlide

/-!
# Handles and dots

Neck cutting turns a handle into two dots, so a torus is two and a closed surface of genus three is
zero: these are the relations of the theory without dots.

## Main definitions

* `ClarkMorrisonWalker.Handle.connected`: a connected surface without seams.

## Main results

* `ClarkMorrisonWalker.Handle.ofSurface_handle`: a handle is two dots.
* `ClarkMorrisonWalker.Handle.ofSurface_twoDots`: two dots are zero.
* `ClarkMorrisonWalker.Handle.ofSurface_torus`: a torus is twice the empty surface.
-/

noncomputable section

namespace ClarkMorrisonWalker.Handle

open CategoryTheory Sum LocalPicture DisorientedSurface SplitSlide

variable {S T : DisorientedSmoothing} [IsEmpty (EndMark S T)]

/-- The pieces of boundary of a surface without seams are the circles of its ends. -/
def circlesEquiv : BoundaryPiece S T PEmpty ≃ S.Circle ⊕ T.Circle where
  toFun := Sum.elim inl (Sum.elim inr fun z => z.1.elim)
  invFun := Sum.elim inl fun c => inr (inl c)
  left_inv := by rintro (c | c | ⟨z, -⟩); exacts [rfl, rfl, z.elim]
  right_inv := by rintro (c | c) <;> rfl

variable (S T) in
/-- The connected surface without seams between two smoothings without marks, of genus `g` and
with `d` dots. -/
def connected (g d : ℕ) : DisorientedSurface S T where
  Seam := PEmpty
  Region := Unit
  seamOf := isEmptyElim
  regionOf _ := ()
  regionOf_step _ _ _ := rfl
  euler _ := 2 - 2 * (g : ℤ) - (Nat.card S.Circle + Nat.card T.Circle : ℕ)
  dots _ := d
  seam_ends z := z.elim
  exists_genus r := ⟨g, by
    rw [natCard_boundaryCurve_of_isEmpty,
      Nat.card_congr ((Equiv.subtypeUnivEquiv fun _ => rfl).trans circlesEquiv), Nat.card_sum]⟩

/-- Gluing a picture without seams, each of whose regions reaches the boundary of its ball, on a
connected surface gives the connected surface with their Euler characteristics and dots added. -/
theorem glue_isHomeomorphic {C : Type} [Finite C] [IsEmpty T.Source] [IsEmpty T.Sink]
    [IsEmpty (EndMark S (T.disjointUnion (DisorientedSmoothing.ofCircles C)))]
    (P : DisorientedSurface (DisorientedSmoothing.ofCircles C) DisorientedSmoothing.empty)
    [IsEmpty P.Seam] [Fintype P.Region] (hP : ∀ r, ∃ c, P.regionOf (inl c) = r) (g g' d d' : ℕ)
    (he : 2 * (g : ℤ) + Nat.card C = 2 * g' + ∑ r, P.euler r)
    (hd : d' = d + ∑ r, P.dots r) :
    ((connected S (T.disjointUnion (DisorientedSmoothing.ofCircles C)) g d).comp
      (P.insertPicture T)).IsHomeomorphic (connected S T g' d') := by
  classical
  let U := T.disjointUnion (DisorientedSmoothing.ofCircles C)
  let f := connected S U g d
  let h := P.insertPicture T
  let : Fintype f.Region := (inferInstance : Fintype Unit)
  let : Fintype T.Circle := Fintype.ofFinite _
  let : Fintype (T.Source × Bool) := Fintype.ofFinite _
  let : Fintype h.Region :=
    (inferInstance : Fintype ((T.Circle ⊕ T.Source × Bool) ⊕ P.Region))
  let : Fintype (U.Source × Bool) := Fintype.ofFinite _
  have : IsEmpty (T.Source × Bool) := inferInstance
  have : IsEmpty U.Source := inferInstanceAs (IsEmpty (T.Source ⊕ PEmpty))
  have : IsEmpty U.Sink := inferInstanceAs (IsEmpty (T.Sink ⊕ PEmpty))
  have hall : ∀ x : h.Region, Quot.mk (f.RegionJoined h) (inr x) = Quot.mk _ (inl ()) := by
    rintro ((c | x) | r)
    · exact (Quot.sound (.inl ⟨inl c, rfl, rfl⟩)).symm
    · exact isEmptyElim x
    · obtain ⟨c, rfl⟩ := hP r
      exact (Quot.sound (.inl ⟨inr c, rfl, rfl⟩)).symm
  have hseam : ∀ a : f.Seam ⊕ h.Seam, False := by
    rintro (z | (s | t) | z)
    exacts [z.elim, isEmptyElim s, isEmptyElim t, isEmptyElim z]
  have hc : Nat.card U.Circle = Nat.card T.Circle + Nat.card C := Nat.card_sum
  refine comp_isHomeomorphic_of (fun a => (hseam a).elim) PEmpty.elim (fun _ => ())
    (fun _ => inl ()) (fun m => isEmptyElim m) (fun _ => rfl) (fun _ _ => rfl) (fun z => z.elim)
    (fun _ => rfl) (fun a => (hseam a).elim) ?_ (fun m => (hseam (inl (f.seamOf (inl m)))).elim)
    (fun m => (hseam (inr (h.seamOf (inr m)))).elim) (fun _ => rfl) (fun _ => rfl)
    (fun z => (hseam (inl z)).elim) (fun z => (hseam (inr z)).elim) ?_ ?_
  · rintro (u | x)
    exacts [rfl, hall x]
  · intro r
    have hb : ∑ x : h.Region, h.euler x = ∑ r, P.euler r := by
      show ∑ x : (T.Circle ⊕ T.Source × Bool) ⊕ P.Region, _ = _
      simp [Fintype.sum_sum_type, h, insertPicture, product]
    refine Eq.trans ?_ (congrArg₂ (· - ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm)
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm))
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm))
    show 2 - 2 * (g' : ℤ) - (Nat.card S.Circle + Nat.card T.Circle : ℕ) =
      (∑ _a : Unit, (2 - 2 * (g : ℤ) - (Nat.card S.Circle + Nat.card U.Circle : ℕ))) +
        ∑ x : h.Region, h.euler x - ∑ _x : U.Source × Bool, 1
    have hz : ∑ _x : U.Source × Bool, (1 : ℤ) = 0 := Finset.sum_eq_zero fun x _ => isEmptyElim x
    rw [Fintype.sum_unique, hb, hc, hz]
    push_cast
    omega
  · intro r
    have hb : ∑ x : h.Region, h.dots x = ∑ r, P.dots r := by
      show ∑ x : (T.Circle ⊕ T.Source × Bool) ⊕ P.Region, _ = _
      simp [Fintype.sum_sum_type, h, insertPicture, product]
    refine Eq.trans ?_ (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm)
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm))
    show d' = (∑ _a : Unit, d) + ∑ x : h.Region, h.dots x
    rw [Fintype.sum_unique, hb, hd]

section relations

variable {R : Type} [CommRing R] {ω : Rˣ} {S T : DisorientedSmoothing} [IsEmpty S.Source]
  [IsEmpty S.Sink] [IsEmpty T.Source] [IsEmpty T.Sink]

local instance : IsEmpty (EndMark S T) :=
  inferInstanceAs (IsEmpty ((S.Source ⊕ S.Sink) ⊕ (T.Source ⊕ T.Sink)))

local instance (C : Type) [Finite C] :
    IsEmpty (EndMark S (T.disjointUnion (DisorientedSmoothing.ofCircles C))) :=
  inferInstanceAs (IsEmpty ((S.Source ⊕ S.Sink) ⊕ ((T.Source ⊕ PEmpty) ⊕ (T.Sink ⊕ PEmpty))))

local instance : IsEmpty tube.Seam := inferInstanceAs (IsEmpty PEmpty)

local instance (C : Type) [Finite C] (d : C → ℕ) : IsEmpty ((discs C).withDots d).Seam :=
  inferInstanceAs (IsEmpty PEmpty)

local instance : Fintype tube.Region := inferInstanceAs (Fintype Unit)

variable (S T)

/-- **A handle is two dots.** -/
theorem ofSurface_handle (g d : ℕ) :
    (DisCob.ofSurface (connected S T (g + 1) d) : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      DisCob.ofSurface (connected S T g (d + 1)) + DisCob.ofSurface (connected S T g (d + 1)) := by
  have hp : ∀ t : Bool → ℕ, (∑ b, t b = 1) →
      (DisCob.ofSurface (connected S (T.disjointUnion (DisorientedSmoothing.ofCircles Bool)) g d) :
          (DisCob.of S : DisCob R ω) ⟶ _) ≫
        DisCob.ofSurface ((discPair.withDots t).insertPicture T) =
      DisCob.ofSurface (connected S T g (d + 1)) := fun t ht => by
    let : Fintype (discPair.withDots t).Region := (inferInstance : Fintype Bool)
    have : IsEmpty (discPair.withDots t).Seam := inferInstanceAs (IsEmpty PEmpty)
    refine ofSurface_comp (glue_isHomeomorphic _ (fun r => ⟨r, rfl⟩) g g d (d + 1) ?_ ?_)
    · show 2 * (g : ℤ) + Nat.card Bool = 2 * g + ∑ _b : Bool, (1 : ℤ)
      simp
    · show d + 1 = d + ∑ b, t b
      rw [ht]
  rw [← ofSurface_comp (glue_isHomeomorphic tube (fun r => ⟨true, rfl⟩) g (g + 1) d d
    (by show 2 * (g : ℤ) + Nat.card Bool = 2 * ((g + 1 : ℕ) : ℤ) + ∑ _r : Unit, (0 : ℤ)
        simp
        omega)
    (by show d = d + ∑ _r : Unit, 0
        simp)), tube_insertPicture_eq, Preadditive.comp_add, hp _ (by simp), hp _ (by simp)]

/-- **Two dots on one region are zero.** -/
theorem ofSurface_twoDots (g d : ℕ) :
    (DisCob.ofSurface (connected S T g (d + 2)) : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) = 0 := by
  let P : DisorientedSurface (DisorientedSmoothing.ofCircles Unit) DisorientedSmoothing.empty :=
    disc.withDots fun _ => 2
  let : Fintype P.Region := (inferInstance : Fintype Unit)
  have : IsEmpty P.Seam := inferInstanceAs (IsEmpty PEmpty)
  have hz : (DisCob.classFunctor R ω).map (glueRelation T
      (⟨_, Finsupp.single P 1⟩ : LocalCombination R)) = 0 := by
    rw [← Functor.map_zero (DisCob.classFunctor R ω)]
    apply CategoryTheory.Quotient.sound
    show _ - 0 ∈ _
    rw [sub_zero]
    exact Submodule.subset_span ⟨_, show (⟨_, Finsupp.single P 1⟩ : LocalCombination R) ∈
      localRelations R ω by simp [localRelations, P], T, 𝟙 _, 𝟙 _, by simp⟩
  have hz' : (DisCob.ofSurface (P.insertPicture T) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of T) =
      0 := by
    rwa [show glueRelation T (⟨_, Finsupp.single P 1⟩ : LocalCombination R) =
      Finsupp.single (DisorientedCobordism.mk (P.insertPicture T)) 1 from
        Finsupp.mapDomain_single] at hz
  rw [← ofSurface_comp (glue_isHomeomorphic P (fun r => ⟨(), rfl⟩) g g d (d + 2)
    (by show 2 * (g : ℤ) + Nat.card Unit = 2 * g + ∑ _r : Unit, (1 : ℤ)
        simp)
    (by show d + 2 = d + ∑ _r : Unit, 2
        simp)), hz', Limits.comp_zero]

/-- A closed connected surface of genus three is zero. -/
theorem ofSurface_genusThree :
    (DisCob.ofSurface (connected DisorientedSmoothing.empty DisorientedSmoothing.empty 3 0) :
      (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = 0 := by
  have : IsEmpty DisorientedSmoothing.empty.Source := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty DisorientedSmoothing.empty.Sink := inferInstanceAs (IsEmpty PEmpty)
  rw [ofSurface_handle _ _ 2 0, ofSurface_handle _ _ 1 (0 + 1), ofSurface_twoDots _ _ 1 0,
    add_zero, add_zero]

/-- A seamless sphere with one dot is the empty surface. -/
theorem ofSurface_dottedSphere :
    (DisCob.ofSurface (connected DisorientedSmoothing.empty DisorientedSmoothing.empty 0 1) :
      (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = 𝟙 _ := by
  let E := DisorientedSmoothing.empty
  have hW : ∀ b : Bool, IsEmpty (bif b then E else E.disjointUnion E).Mark ∧
      IsEmpty (bif b then E else E.disjointUnion E).Circle := fun b => by
    cases b
    · exact ⟨inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty))),
        inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))⟩
    · exact ⟨inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty)), inferInstanceAs (IsEmpty PEmpty)⟩
  have : IsEmpty (EndMark E (E.disjointUnion E)) :=
    ⟨fun m => m.elim (hW true).1.false (hW false).1.false⟩
  have : IsEmpty E.Circle := (hW true).2
  have : IsEmpty (E.disjointUnion E).Circle := (hW false).2
  let f := emptySurface E (E.disjointUnion E)
  let : Fintype f.Region := (inferInstance : Fintype PEmpty)
  let : Fintype ((E.disjointUnion E).Source × Bool) :=
    (inferInstance : Fintype ((PEmpty ⊕ PEmpty) × Bool))
  let : Fintype ((sphere.withDots fun _ => 1).insertPicture E).Region :=
    (inferInstance : Fintype ((PEmpty ⊕ PEmpty × Bool) ⊕ Unit))
  let : Fintype ((DisorientedSurface.product E).insertPicture E).Region :=
    (inferInstance : Fintype ((PEmpty ⊕ PEmpty × Bool) ⊕ (PEmpty ⊕ PEmpty × Bool)))
  let ψ : f.Region ⊕ ((sphere.withDots fun _ => 1).insertPicture E).Region → Unit := fun _ => ()
  have h1 : (f.comp ((sphere.withDots fun _ => 1).insertPicture E)).IsHomeomorphic
      (connected E E 0 1) := by
    refine comp_isHomeomorphic_of (fun a => ?_) PEmpty.elim ψ (fun _ => inr (inr ()))
      (fun m => ((hW false).1.false m).elim) (fun c => isEmptyElim c)
      (fun m => ((hW false).1.false m).elim)
      (fun z => z.elim) (fun _ => rfl) (fun a => ?_) ?_ (fun m => ((hW true).1.false m).elim)
      (fun m => ((hW true).1.false m).elim) (fun c => isEmptyElim c) (fun c => isEmptyElim c)
      (fun z => z.elim) (fun z => ?_) ?_ ?_
    · rcases a with z | (m | z)
      exacts [z.elim, ((hW true).1.false m).elim, z.elim]
    · rcases a with z | (m | z)
      exacts [z.elim, ((hW true).1.false m).elim, z.elim]
    · rintro (r | ((c | x) | u))
      exacts [r.elim, c.elim, x.1.elim, rfl]
    · rcases z with m | z
      exacts [((hW true).1.false m).elim, z.elim]
    · intro r
      refine Eq.trans ?_ (congrArg₂ (· - ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm)
        (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm))
        (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm))
      show 2 - 2 * (0 : ℤ) - (Nat.card PEmpty + Nat.card PEmpty : ℕ) =
        (∑ a : PEmpty, PEmpty.elim a) +
          (∑ a : (PEmpty ⊕ PEmpty × Bool) ⊕ Unit,
            Sum.elim (Sum.elim (fun _ => (0 : ℤ)) fun _ => 1) (fun _ => 2) a) -
          ∑ _x : (PEmpty ⊕ PEmpty) × Bool, 1
      simp [Fintype.sum_sum_type]
    · intro r
      refine Eq.trans ?_ (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm)
        (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm))
      show 1 = (∑ a : PEmpty, PEmpty.elim a) +
        ∑ a : (PEmpty ⊕ PEmpty × Bool) ⊕ Unit, Sum.elim (fun _ => 0) (fun _ => 1) a
      simp [Fintype.sum_sum_type]
  have h2 : (f.comp ((DisorientedSurface.product E).insertPicture E)).IsHomeomorphic
      (DisorientedSurface.product E) := by
    have : IsEmpty (f.comp ((DisorientedSurface.product E).insertPicture E)).Region :=
      ⟨fun q => Quot.inductionOn q fun r => by
        rcases r with r | ((c | x) | (c | x))
        exacts [r.elim, c.elim, x.1.elim, c.elim, x.1.elim]⟩
    have : IsEmpty (f.comp ((DisorientedSurface.product E).insertPicture E)).Seam :=
      ⟨fun q => Quot.inductionOn q fun r => by
        rcases r with r | (m | m)
        exacts [r.elim, (hW true).1.false m, (hW true).1.false m]⟩
    have : IsEmpty (DisorientedSurface.product E).Region :=
      inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty × Bool))
    have : IsEmpty (DisorientedSurface.product E).Seam := (hW true).1
    exact ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _,
      fun m => m.elim (fun x => ((hW true).1.false x).elim) fun x => ((hW true).1.false x).elim, fun p => isEmptyElim
        ((f.comp ((DisorientedSurface.product E).insertPicture E)).regionOf p),
      fun r => isEmptyElim r, fun r => isEmptyElim r⟩
  rw [← ofSurface_comp h1, ofSurface_insertPicture_eq (Q := DisorientedSurface.product E)
    (a := (1 : R)) (by simp [localRelations, E]), one_smul, ofSurface_comp h2]
  exact DisCob.ofSurface_product

/-- **A torus is two.** -/
theorem ofSurface_torus :
    (DisCob.ofSurface (connected DisorientedSmoothing.empty DisorientedSmoothing.empty 1 0) :
      (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = (2 : R) • 𝟙 _ := by
  have : IsEmpty DisorientedSmoothing.empty.Source := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty DisorientedSmoothing.empty.Sink := inferInstanceAs (IsEmpty PEmpty)
  rw [ofSurface_handle _ _ 0 0, zero_add, ofSurface_dottedSphere, two_smul]

end relations

end ClarkMorrisonWalker.Handle
