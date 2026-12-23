import Canon.CobordismLow.Structured.Proofs.Assembly.Glue

/-!
# Locality over intersection-closed families of subdiagrams

Let `s K` be subdiagrams indexed by a well-founded meet semilattice, with
`s K ∩ s K' ≤ s (K ⊓ K')`.  If the trace of a subdiagram `W` is local in each `s K`, then `W` is
local in its union with all of them.  No finiteness is needed: lifts are built by recursion on
`K`, and each step is local by induction.

## Main results

* `CobordismLow.Local.Sub.isLocal_union_iUnion`: the locality of such a union.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.Local.Sub

variable {N : ℕ} {F A B : Diagram N} {ι : Type} [SemilatticeInf ι]

/-- The subdiagram `W` together with the members of a family indexed by a set of indices, as the
union of an option-indexed family. -/
def withMembers (W : Sub F) (s : ι → Sub F) (D : Set ι) : Option D → Sub F
  | none => W
  | some K => s K.1

/-- The part of the member `K` from the trace of `W` and the smaller members. -/
def below (W : Sub F) (s : ι → Sub F) (K : ι) : Sub F :=
  iUnion (withMembers (inter W (s K)) s (Set.Iio K))

variable (W : Sub F) (s : ι → Sub F) (hmono : Monotone s)

include hmono in
/-- The part below a member lies in it. -/
theorem below_le (K : ι) : below W s K ≤ s K := by
  rintro d l z ⟨_ | K', h⟩
  · exact h.2
  · exact hmono (le_of_lt K'.2) z h

/-- Lifts on the members, by recursion on the index: a lift at `K` agrees with the given map and
with the lifts at the smaller indices, as far as these exist. -/
def IsStep (p : A ⟶ B) {U : Sub F} (v : U.toDiagram ⟶ B) (u : W.toDiagram ⟶ A) {K : ι}
    (g : ∀ K', K' < K → Option ((s K').toDiagram ⟶ A)) (f : (s K).toDiagram ⟶ A) : Prop :=
  Agree (f ≫ p) v ∧ Agree f u ∧ ∀ K' (h : K' < K), ∀ f' ∈ g K' h, Agree f' f

variable [WellFoundedLT ι]

open Classical in
/-- A chosen system of lifts on the members. -/
noncomputable def stepLift (p : A ⟶ B) {U : Sub F} (v : U.toDiagram ⟶ B)
    (u : W.toDiagram ⟶ A) : ∀ K, Option ((s K).toDiagram ⟶ A) :=
  WellFounded.fix wellFounded_lt fun _ g ↦
    if h : ∃ f, IsStep W s p v u g f then some h.choose else none

open Classical in
/-- The recursion for the chosen lifts. -/
theorem stepLift_eq (p : A ⟶ B) {U : Sub F} (v : U.toDiagram ⟶ B) (u : W.toDiagram ⟶ A) (K : ι) :
    stepLift W s p v u K =
      if h : ∃ f, IsStep W s p v u (fun K' _ ↦ stepLift W s p v u K') f then some h.choose
        else none :=
  WellFounded.fix_eq _ _ K

/-- A chosen lift is a step over the chosen lifts at the smaller indices. -/
theorem isStep_stepLift {p : A ⟶ B} {U : Sub F} {v : U.toDiagram ⟶ B} {u : W.toDiagram ⟶ A}
    {K : ι} {f : (s K).toDiagram ⟶ A} (hf : stepLift W s p v u K = some f) :
    IsStep W s p v u (fun K' _ ↦ stepLift W s p v u K') f := by
  classical
  rw [stepLift_eq] at hf
  split_ifs at hf with h
  exact Option.some_injective _ hf ▸ h.choose_spec

/-- Chosen lifts on two members agree when there is one on their meet. -/
theorem agree_stepLift (hinf : ∀ K K', inter (s K) (s K') ≤ s (K ⊓ K')) {p : A ⟶ B} {U : Sub F}
    {v : U.toDiagram ⟶ B} {u : W.toDiagram ⟶ A} {K K' : ι} {f : (s K).toDiagram ⟶ A}
    {f' : (s K').toDiagram ⟶ A} (hf : stepLift W s p v u K = some f)
    (hf' : stepLift W s p v u K' = some f') (hm : (stepLift W s p v u (K ⊓ K')).isSome) :
    Agree f f' := by
  intro d l z hz hz'
  obtain ⟨fm, hfm⟩ := Option.isSome_iff_exists.1 hm
  have key : ∀ {L : ι} {e : (s L).toDiagram ⟶ A}, stepLift W s p v u L = some e → K ⊓ K' ≤ L →
      ∀ hL : (s L).Mem z, val fm z (hinf K K' z ⟨hz, hz'⟩) = val e z hL := by
    intro L e he hle hL
    rcases hle.eq_or_lt with h | h
    · subst h
      obtain rfl : fm = e := Option.some_injective _ (hfm.symm.trans he)
      rfl
    · exact (isStep_stepLift W s he).2.2 _ h fm hfm z _ hL
  exact (key hf inf_le_left hz).symm.trans (key hf' inf_le_right hz')

include hmono in
/-- Lifts against the tests extend from `W` to the union with the members of a lower set of
indices when they extend from the part below each member to it. -/
theorem llp_union (hinf : ∀ K K', inter (s K) (s K') ≤ s (K ⊓ K')) (D : Set ι)
    (hD : IsLowerSet D)
    (hstep : ∀ K ∈ D, localisationTests.llp (homOfLE (below_le W s hmono K))) :
    localisationTests.llp (homOfLE
      (show W ≤ iUnion (withMembers W s D) from fun _ _ _ h ↦ ⟨none, h⟩)) := by
  classical
  intro A B p hp
  constructor
  intro u v sq
  have huv : Agree (u ≫ p) v := fun z hW hU ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app sq.w _) _) ⟨z, hW⟩
  let g := stepLift W s p v u
  have hspec : ∀ {K f}, g K = some f → IsStep W s p v u (fun K' _ ↦ g K') f :=
    isStep_stepLift W s
  have hagree : ∀ {K K'} {f f'}, g K = some f → g K' = some f' → (g (K ⊓ K')).isSome →
      Agree f f' := agree_stepLift W s hinf
  have hall : ∀ K ∈ D, (g K).isSome := fun K ↦ by
    induction K using WellFoundedLT.induction with
    | _ K ih =>
      intro hK
      let f : ∀ i, (withMembers (inter W (s K)) s (Set.Iio K) i).toDiagram ⟶ A
        | none => homOfLE (inter_le_left W (s K)) ≫ u
        | some K' => (g K'.1).get (ih K'.1 K'.2 (hD (le_of_lt K'.2) hK))
      have hf : ∀ i j, Agree (f i) (f j) := by
        rintro (_ | K') (_ | K'') d l z hi hj
        · rfl
        · exact ((hspec (Option.some_get _).symm).2.1 z hj hi.1).symm
        · exact (hspec (Option.some_get _).symm).2.1 z hi hj.1
        · refine hagree (Option.some_get _).symm (Option.some_get _).symm
            (ih _ (lt_of_le_of_lt inf_le_left K'.2) (hD ?_ hK)) z hi hj
          exact le_of_lt (lt_of_le_of_lt inf_le_left K'.2)
      have hlp := hstep K hK p hp
      have hv : s K ≤ iUnion (withMembers W s D) := fun _ _ _ h ↦ ⟨some ⟨K, hK⟩, h⟩
      have sq' : CommSq (glue _ f hf) (homOfLE (below_le W s hmono K)) p (homOfLE hv ≫ v) := by
        refine ⟨hom_ext fun {d l} z hz ↦ ?_⟩
        obtain ⟨_ | K', h⟩ := hz
        · exact (congrArg ((p.app d).app l) (val_glue _ f hf none _ h)).trans
            (huv z h.1 (hv z h.2))
        · exact (congrArg ((p.app d).app l) (val_glue _ f hf (some K') _ h)).trans
            ((hspec (Option.some_get _).symm).1 z h (hv z (hmono (le_of_lt K'.2) z h)))
      have : sq'.HasLift := hlp.sq_hasLift sq'
      have hex : ∃ e : (s K).toDiagram ⟶ A, IsStep W s p v u (fun K' _ ↦ g K') e := by
        have left : ∀ i, Agree (f i) sq'.lift := fun i d l z hi hK' ↦ by
          have hb : (below W s K).Mem z := ⟨i, hi⟩
          refine (val_glue _ f hf i hb hi).symm.trans ?_
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app
            (NatTrans.congr_app sq'.fac_left d) l) ⟨z, hb⟩).symm
        refine ⟨sq'.lift, fun {d l} z hz hz' ↦ ?_, fun z hz hz' ↦ ?_, fun K' h e he d l z hz hz' ↦
            ?_⟩
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app
            (NatTrans.congr_app sq'.fac_right d) l) ⟨z, hz⟩
        · exact (left none z ⟨hz', hz⟩ hz).symm
        · refine Eq.trans ?_ (left (some ⟨K', h⟩) z hz hz')
          exact congrArg (fun q ↦ val q z hz) (Option.get_of_eq_some _ he).symm
      rw [show g K = _ from stepLift_eq W s p v u K, dif_pos hex]
      rfl
  let f : ∀ i, (withMembers W s D i).toDiagram ⟶ A
    | none => u
    | some K => (g K.1).get (hall K.1 K.2)
  have hf : ∀ i j, Agree (f i) (f j) := by
    rintro (_ | K) (_ | K') d l z hi hj
    · rfl
    · exact ((hspec (Option.some_get _).symm).2.1 z hj hi).symm
    · exact (hspec (Option.some_get _).symm).2.1 z hi hj
    · exact hagree (Option.some_get _).symm (Option.some_get _).symm
        (hall _ (hD inf_le_left K.2)) z hi hj
  refine CommSq.HasLift.mk' ⟨glue _ f hf, hom_ext fun z hz ↦ val_glue _ f hf none _ hz,
    hom_ext fun {d l} z hz ↦ ?_⟩
  obtain ⟨_ | K, h⟩ := id hz
  · exact (congrArg ((p.app d).app l) (val_glue _ f hf none hz h)).trans (huv z h hz)
  · exact (congrArg ((p.app d).app l) (val_glue _ f hf (some K) hz h)).trans
      ((hspec (Option.some_get _).symm).1 z h hz)

include hmono in
/-- If the trace of a subdiagram is local in each member of an intersection-closed family with a
well-founded index semilattice, then the part below each member is local in it. -/
theorem llp_below (hinf : ∀ K K', inter (s K) (s K') ≤ s (K ⊓ K'))
    (h : ∀ K, IsLocal (homOfLE (inter_le_right W (s K)))) (K : ι) :
    localisationTests.llp (homOfLE (below_le W s hmono K)) := by
  induction K using WellFoundedLT.induction with
  | _ K ih =>
    have hsub : ∀ K' ∈ Set.Iio K,
        localisationTests.llp (homOfLE (below_le (inter W (s K)) s hmono K')) := by
      intro K' hK'
      have e : inter (inter W (s K)) (s K') = inter W (s K') := Sub.ext fun z ↦
        ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, hmono (le_of_lt hK') z h.2⟩, h.2⟩⟩
      have e' : below (inter W (s K)) s K' = below W s K' := by
        rw [below, below, e]
      have := ih K' hK'
      revert this
      generalize below_le (inter W (s K)) s hmono K' = q
      revert q
      rw [e']
      exact fun _ h ↦ h
    have hU := isLocal_of_llp (llp_union (inter W (s K)) s hmono hinf (Set.Iio K)
      (isLowerSet_Iio K) hsub)
    exact (hU.of_comp_left (β := homOfLE (below_le W s hmono K)) (h K)).llp

include hmono in
/-- **Unions of intersection-closed families.** If the trace of a subdiagram `W` is local in each
member of a monotone family of subdiagrams indexed by a well-founded meet semilattice, closed
under intersections, then `W` is local in every subdiagram covered by it and the family which
contains them. -/
theorem isLocal_union_iUnion (hinf : ∀ K K', inter (s K) (s K') ≤ s (K ⊓ K'))
    (h : ∀ K, IsLocal (homOfLE (inter_le_right W (s K)))) {U : Sub F} (hW : W ≤ U)
    (hs : ∀ K, s K ≤ U)
    (hcover : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l), U.Mem z →
      W.Mem z ∨ ∃ K, (s K).Mem z) : IsLocal (homOfLE hW) := by
  have e : iUnion (withMembers W s Set.univ) = U := by
    refine Sub.ext fun z ↦ ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨_ | K, hz⟩
      · exact hW z hz
      · exact hs K.1 z hz
    · exact (hcover z hz).elim (fun h ↦ ⟨none, h⟩) fun ⟨K, h⟩ ↦ ⟨some ⟨K, trivial⟩, h⟩
  subst e
  exact isLocal_of_llp (llp_union W s hmono hinf Set.univ isLowerSet_univ
    fun K _ ↦ llp_below W s hmono hinf h K)

end CobordismLow.Local.Sub
