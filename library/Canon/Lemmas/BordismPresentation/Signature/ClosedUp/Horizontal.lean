/-
The closed-up 3-manifold of a horizontal composite is made of those of the two bordisms.
-/
import Canon.Bordism.SignatureGluing
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Rim
import Canon.Lemmas.Topology.GluedSpace

/-!
# Closed-up 3-manifolds of horizontal composites

Let `h` be a gluing of `f` and `g`, `h'` one of `f'` and `g'`, and let `Z` be a horizontal gluing
of the bordisms of `x`, from `f` to `f'`, and `y`, from `g` to `g'`.  Every closed-up 3-manifold
of `Z` is the closed-up 3-manifolds of `x` and of `y` without the insides of the two cylinders
over the bounding surface of the middle object, meeting along the rim of that cylinder.

## Main results

* `BordismB.CSig.IsJoinedClosedUp`: this, for two maps of the closed-up 3-manifolds.
* `BordismB.CSig.exists_isJoinedClosedUp`: such maps exist.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace BordismB.CSig

open ClosedOrientedManifold (empty)
open Unoriented.BordismB.TwoBordism (halfLineMk_zero_lt)

variable {A B C : Obj} {f f' : Hom A B} {g g' : Hom B C} {h h' : Hom A C}

/-- The points of the closed-up 3-manifold of `x` off the inside of its outgoing cylinder. -/
def offOut (x : TwoHom f f') : Set x.closed.carrier :=
  {d | ∀ q, x.inclOut q = d → InRim B q}

/-- The points of the closed-up 3-manifold of `y` off the inside of its incoming cylinder. -/
def offIn (y : TwoHom g g') : Set y.closed.carrier :=
  {e | ∀ q, y.inclIn q = e → InRim B q}

/-- The maps `β` and `γ` make the closed 3-manifold `V`, with the five inclusions of the pieces
of a horizontal composite, out of the closed-up 3-manifolds of `x` and of `y`: they are the
inclusions of the pieces, they agree on the rim of the middle cylinder, and the images of the
points off the insides of the two copies of this cylinder cover and meet only there. -/
structure IsJoinedClosedUp (x : TwoHom f f') (y : TwoHom g g')
    {Z : TwoBordism h.bordism h'.bordism}
    (V : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1)))
    (iS : h.bounding.carrier → V.carrier)
    (iIn : (TwoBordism.cylinder A.bounding).carrier → V.carrier)
    (iX : Z.carrier → V.carrier)
    (iOut : (TwoBordism.cylinder C.bounding.reverse).carrier → V.carrier)
    (iT : h'.bounding.carrier → V.carrier)
    (k₁ : f.bounding.carrier → h.bounding.carrier) (k₂ : g.bounding.carrier → h.bounding.carrier)
    (l₁ : f'.bounding.carrier → h'.bounding.carrier)
    (l₂ : g'.bounding.carrier → h'.bounding.carrier)
    (j : x.bordism.carrier → Z.carrier) (j' : y.bordism.carrier → Z.carrier)
    (β : x.closed.carrier → V.carrier) (γ : y.closed.carrier → V.carrier) : Prop where
  left_source : ∀ p, β (x.inclSource p) = iS (k₁ p)
  left_in : ∀ p, β (x.inclIn p) = iIn p
  left_bordism : ∀ p, β (x.inclBordism p) = iX (j p)
  left_target : ∀ p, β (x.inclTarget p) = iT (l₁ p)
  right_source : ∀ p, γ (y.inclSource p) = iS (k₂ p)
  right_bordism : ∀ p, γ (y.inclBordism p) = iX (j' p)
  right_out : ∀ p, γ (y.inclOut p) = iOut p
  right_target : ∀ p, γ (y.inclTarget p) = iT (l₂ p)
  rim : ∀ q, InRim B q → β (x.inclOut q) = γ (y.inclIn q)
  injOn_left : InjOn β (offOut x)
  injOn_right : InjOn γ (offIn y)
  meet : ∀ d ∈ offOut x, ∀ e ∈ offIn y, β d = γ e →
    ∃ q, InRim B q ∧ x.inclOut q = d ∧ y.inclIn q = e
  cover : ∀ z, z ∈ β '' (offOut x) ∨ z ∈ γ '' (offIn y)

/-- **The closed-up 3-manifold of a horizontal composite.** -/
theorem exists_isJoinedClosedUp {a₁ : f.bordism.carrier → h.bordism.carrier}
    {a₂ : g.bordism.carrier → h.bordism.carrier} {b₁ : f'.bordism.carrier → h'.bordism.carrier}
    {b₂ : g'.bordism.carrier → h'.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    (hh : f.IsGluing g h a₁ a₂ k₁ k₂) (hh' : f'.IsGluing g' h' b₁ b₂ l₁ l₂)
    (x : TwoHom f f') (y : TwoHom g g') {Z : TwoBordism h.bordism h'.bordism}
    {j : x.bordism.carrier → Z.carrier} {j' : y.bordism.carrier → Z.carrier}
    (hZ : TwoBordism.IsHorizontalGluing x.bordism y.bordism Z a₁ a₂ b₁ b₂ j j')
    {V : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))}
    {iS : h.bounding.carrier → V.carrier}
    {iIn : (TwoBordism.cylinder A.bounding).carrier → V.carrier} {iX : Z.carrier → V.carrier}
    {iOut : (TwoBordism.cylinder C.bounding.reverse).carrier → V.carrier}
    {iT : h'.bounding.carrier → V.carrier}
    (hV : IsClosedUpBordism Z V iS iIn iX iOut iT) :
    ∃ β γ, IsJoinedClosedUp x y V iS iIn iX iOut iT k₁ k₂ l₁ l₂ j j' β γ := by
  obtain ⟨-, hK, eI, eS₁, eS₂, eO⟩ := hh
  obtain ⟨-, hK', eI', eS₁', eS₂', eO'⟩ := hh'
  obtain ⟨hA, hB, hZs, ⟨ε₁, hε₁, hin⟩, ⟨ε₂, hε₂, hout⟩, ⟨ε₃, hε₃, hsrc⟩, ⟨ε₄, hε₄, htgt⟩⟩ := hZ
  have Fx := x.isClosedUp.faces
  have Fy := y.isClosedUp.faces
  obtain ⟨⟨vSI, vSX, vSO⟩, ⟨vTI, vTX, vTO⟩, vIX, vXO⟩ := hV.faces
  obtain ⟨⟨xSI, xSX, xSO⟩, ⟨xTI, xTX, xTO⟩, xIX, xXO⟩ := Fx
  obtain ⟨⟨ySI, ySX, ySO⟩, ⟨yTI, yTX, yTO⟩, yIX, yXO⟩ := Fy
  -- the faces of `Z` are those of the two pieces
  have zS₁ : ∀ p, Z.sourceCollar (halfLineMk 0, a₁ p) =
      j (x.bordism.sourceCollar (halfLineMk 0, p)) := fun p =>
    ((hsrc _ (halfLineMk_zero_lt hε₃ p)).1 p).symm
  have zS₂ : ∀ p, Z.sourceCollar (halfLineMk 0, a₂ p) =
      j' (y.bordism.sourceCollar (halfLineMk 0, p)) := fun p =>
    ((hsrc _ (halfLineMk_zero_lt hε₃ p)).2 p).symm
  have zT₁ : ∀ p, Z.targetCollar (halfLineMk 0, b₁ p) =
      j (x.bordism.targetCollar (halfLineMk 0, p)) := fun p =>
    ((htgt _ (halfLineMk_zero_lt hε₄ p)).1 p).symm
  have zT₂ : ∀ p, Z.targetCollar (halfLineMk 0, b₂ p) =
      j' (y.bordism.targetCollar (halfLineMk 0, p)) := fun p =>
    ((htgt _ (halfLineMk_zero_lt hε₄ p)).2 p).symm
  have zIn : ∀ c, Z.inCollar (halfLineMk 0, c) = j (x.bordism.inCollar (halfLineMk 0, c)) :=
    fun c => (hin (_, c) (halfLineMk_zero_lt hε₁ c)).symm
  have zOut : ∀ c, Z.outCollar (halfLineMk 0, c) = j' (y.bordism.outCollar (halfLineMk 0, c)) :=
    fun c => (hout (_, c) (halfLineMk_zero_lt hε₂ c)).symm
  have hseam : ∀ c, j (x.bordism.outCollar (halfLineMk 0, c)) =
      j' (y.bordism.inCollar (halfLineMk 0, c)) := fun c =>
    (hZs.2.2.1.2 _ _).2 ⟨c, rfl, rfl⟩
  have hpiece : ∀ p, k₁ (f.boundaryIncl (f.inclOut p)) = k₂ (g.boundaryIncl (g.inclIn p)) :=
    fun p => (hK.2.2.1.2 _ _).2 ⟨p, rfl, rfl⟩
  have hpiece' : ∀ p, l₁ (f'.boundaryIncl (f'.inclOut p)) = l₂ (g'.boundaryIncl (g'.inclIn p)) :=
    fun p => (hK'.2.2.1.2 _ _).2 ⟨p, rfl, rfl⟩
  -- the two maps
  obtain ⟨β, β₁, β₂, β₃, β₅⟩ := x.isClosedUp.exists_map_off_out
    (φS := iS ∘ k₁) (φI := iIn) (φX := iX ∘ j) (φT := iT ∘ l₁)
    (fun p => (congrArg iS (eI p)).symm.trans (vSI p))
    (fun p => (congrArg iS (eS₁ p)).symm.trans ((vSX _).trans (congrArg iX (zS₁ p))))
    (fun p => (congrArg iT (eI' p)).symm.trans (vTI p))
    (fun p => (congrArg iT (eS₁' p)).symm.trans ((vTX _).trans (congrArg iX (zT₁ p))))
    (fun u z => (vIX u z).trans (congrArg iX (zIn _)))
  obtain ⟨γ, γ₁, γ₃, γ₄, γ₅⟩ := y.isClosedUp.exists_map_off_in
    (φS := iS ∘ k₂) (φX := iX ∘ j') (φO := iOut) (φT := iT ∘ l₂)
    (fun p => (congrArg iS (eO p)).symm.trans (vSO p))
    (fun p => (congrArg iS (eS₂ p)).symm.trans ((vSX _).trans (congrArg iX (zS₂ p))))
    (fun p => (congrArg iT (eO' p)).symm.trans (vTO p))
    (fun p => (congrArg iT (eS₂' p)).symm.trans ((vTX _).trans (congrArg iX (zT₂ p))))
    (fun u z => (congrArg iX (zOut _)).symm.trans (vXO u z))
  have hrim : ∀ q, InRim B q → β (x.inclOut q) = γ (y.inclIn q) := by
    rintro ⟨u, p⟩ (hu | hu | ⟨z, hz⟩)
    · obtain rfl : u = 0 := hu
      exact (congrArg β (xSO p)).symm.trans ((β₁ _).trans ((congrArg iS (hpiece p)).trans
        ((γ₁ _).symm.trans (congrArg γ (ySI p)))))
    · obtain rfl : u = 1 := hu
      exact (congrArg β (xTO p)).symm.trans ((β₅ _).trans ((congrArg iT (hpiece' p)).trans
        ((γ₅ _).symm.trans (congrArg γ (yTI p)))))
    · obtain rfl : B.bounding.outEnd z = p := hz
      exact (congrArg β (xXO u z)).symm.trans ((β₃ _).trans ((congrArg iX (hseam _)).trans
        ((γ₃ _).symm.trans (congrArg γ (yIX u z)).symm)))
  -- the comparison with the two manifolds glued along the cylinder
  let aX : Icc (0 : ℝ) 1 × B.bounding.carrier → x.closed.carrier := fun q => x.inclOut q
  let aY : Icc (0 : ℝ) 1 × B.bounding.carrier → y.closed.carrier := fun q => y.inclIn q
  have haX : Injective aX := x.isClosedUp.injective_out
  have haY : Injective aY := y.isClosedUp.injective_in
  let inl := GluedSpace.inl aX aY
  let inr := GluedSpace.inr aX aY
  obtain ⟨bS, bS₁, bS₂⟩ := BordismPresentation.Signature.exists_map_of_cover hK.2.1.1 hK.2.1.2
    hK.2.2.1.1 (u := inl ∘ x.inclSource) (v := inr ∘ y.inclSource) fun p p' hp => by
      obtain ⟨z, rfl, rfl⟩ := (hK.2.2.1.2 p p').1 hp
      exact (congrArg inl (xSO z)).trans
        ((GluedSpace.inl_seam (a := aX) (b := aY) _).trans (congrArg inr (ySI z)).symm)
  obtain ⟨bT, bT₁, bT₂⟩ := BordismPresentation.Signature.exists_map_of_cover hK'.2.1.1 hK'.2.1.2
    hK'.2.2.1.1 (u := inl ∘ x.inclTarget) (v := inr ∘ y.inclTarget) fun p p' hp => by
      obtain ⟨z, rfl, rfl⟩ := (hK'.2.2.1.2 p p').1 hp
      exact (congrArg inl (xTO z)).trans
        ((GluedSpace.inl_seam (a := aX) (b := aY) _).trans (congrArg inr (yTI z)).symm)
  obtain ⟨bX, bX₁, bX₂⟩ := BordismPresentation.Signature.exists_map_of_cover hZs.2.1.1 hZs.2.1.2
    hZs.2.2.1.1 (u := inl ∘ x.inclBordism) (v := inr ∘ y.inclBordism) fun p p' hp => by
      obtain ⟨c, rfl, rfl⟩ := (hZs.2.2.1.2 p p').1 hp
      obtain ⟨⟨u, z⟩, rfl⟩ := (cylinderDiffeomorph B.manifold).symm.surjective c
      exact (congrArg inl (xXO u z)).trans
        ((GluedSpace.inl_seam (a := aX) (b := aY) _).trans (congrArg inr (yIX u z)))
  obtain ⟨b, b₁', b₂', b₃', b₄', b₅'⟩ := hV.exists_map (φS := bS) (φI := inl ∘ x.inclIn)
    (φX := bX) (φO := inr ∘ y.inclOut) (φT := bT)
    ⟨⟨fun p => ((congrArg bS (eI p)).trans (bS₁ _)).trans (congrArg inl (xSI p)),
      fun p => by
        rcases hA.exists_eq p with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · exact ((congrArg bS (eS₁ w)).trans (bS₁ _)).trans ((congrArg inl (xSX w)).trans
            ((bX₁ _).symm.trans (congrArg bX (zS₁ w)).symm))
        · exact ((congrArg bS (eS₂ w)).trans (bS₂ _)).trans ((congrArg inr (ySX w)).trans
            ((bX₂ _).symm.trans (congrArg bX (zS₂ w)).symm)),
      fun p => ((congrArg bS (eO p)).trans (bS₂ _)).trans (congrArg inr (ySO p))⟩,
    ⟨fun p => ((congrArg bT (eI' p)).trans (bT₁ _)).trans (congrArg inl (xTI p)),
      fun p => by
        rcases hB.exists_eq p with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · exact ((congrArg bT (eS₁' w)).trans (bT₁ _)).trans ((congrArg inl (xTX w)).trans
            ((bX₁ _).symm.trans (congrArg bX (zT₁ w)).symm))
        · exact ((congrArg bT (eS₂' w)).trans (bT₂ _)).trans ((congrArg inr (yTX w)).trans
            ((bX₂ _).symm.trans (congrArg bX (zT₂ w)).symm)),
      fun p => ((congrArg bT (eO' p)).trans (bT₂ _)).trans (congrArg inr (yTO p))⟩,
    fun u z => (congrArg inl (xIX u z)).trans ((bX₁ _).symm.trans (congrArg bX (zIn _)).symm),
    fun u z => ((congrArg bX (zOut _)).trans (bX₂ _)).trans (congrArg inr (yXO u z))⟩
  -- it undoes the two maps
  have hxc : ∀ d ∈ offOut x, d ∈ range x.inclSource ∨ d ∈ range x.inclIn ∨
      d ∈ range x.inclBordism ∨ d ∈ range x.inclTarget := by
    intro d hd
    rcases x.isClosedUp.eq_cases d with hm | hm | hm | ⟨q, rfl⟩ | hm
    · exact Or.inl hm
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr (Or.inl hm))
    · rcases hd q rfl with hu | hu | ⟨z, hz⟩ <;> obtain ⟨u, p⟩ := q
      · obtain rfl : u = 0 := hu
        exact Or.inl ⟨_, xSO p⟩
      · obtain rfl : u = 1 := hu
        exact Or.inr (Or.inr (Or.inr ⟨_, xTO p⟩))
      · obtain rfl : B.bounding.outEnd z = p := hz
        exact Or.inr (Or.inr (Or.inl ⟨_, xXO u z⟩))
    · exact Or.inr (Or.inr (Or.inr hm))
  have hyc : ∀ e ∈ offIn y, e ∈ range y.inclSource ∨ e ∈ range y.inclBordism ∨
      e ∈ range y.inclOut ∨ e ∈ range y.inclTarget := by
    intro e he
    rcases y.isClosedUp.eq_cases e with hm | ⟨q, rfl⟩ | hm | hm | hm
    · exact Or.inl hm
    · rcases he q rfl with hu | hu | ⟨z, hz⟩ <;> obtain ⟨u, p⟩ := q
      · obtain rfl : u = 0 := hu
        exact Or.inl ⟨_, ySI p⟩
      · obtain rfl : u = 1 := hu
        exact Or.inr (Or.inr (Or.inr ⟨_, yTI p⟩))
      · obtain rfl : B.bounding.outEnd z = p := hz
        exact Or.inr (Or.inl ⟨_, (yIX u z).symm⟩)
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr (Or.inl hm))
    · exact Or.inr (Or.inr (Or.inr hm))
  have hbβ : ∀ d ∈ offOut x, b (β d) = inl d := by
    intro d hd
    rcases hxc d hd with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact (congrArg b (β₁ p)).trans ((b₁' _).trans (bS₁ p))
    · exact (congrArg b (β₂ p)).trans (b₂' _)
    · exact (congrArg b (β₃ p)).trans ((b₃' _).trans (bX₁ p))
    · exact (congrArg b (β₅ p)).trans ((b₅' _).trans (bT₁ p))
  have hbγ : ∀ e ∈ offIn y, b (γ e) = inr e := by
    intro e he
    rcases hyc e he with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact (congrArg b (γ₁ p)).trans ((b₁' _).trans (bS₂ p))
    · exact (congrArg b (γ₃ p)).trans ((b₃' _).trans (bX₂ p))
    · exact (congrArg b (γ₄ p)).trans (b₄' _)
    · exact (congrArg b (γ₅ p)).trans ((b₅' _).trans (bT₂ p))
  have hoffS : ∀ p, x.inclSource p ∈ offOut x := fun p q hq =>
    x.isClosedUp.inRim_of_mem_out (Or.inl ⟨p, hq.symm⟩)
  have hoffI : ∀ p, x.inclIn p ∈ offOut x := fun p q hq =>
    x.isClosedUp.inRim_of_mem_out (Or.inr (Or.inl ⟨p, hq.symm⟩))
  have hoffX : ∀ p, x.inclBordism p ∈ offOut x := fun p q hq =>
    x.isClosedUp.inRim_of_mem_out (Or.inr (Or.inr (Or.inl ⟨p, hq.symm⟩)))
  have hoffT : ∀ p, x.inclTarget p ∈ offOut x := fun p q hq =>
    x.isClosedUp.inRim_of_mem_out (Or.inr (Or.inr (Or.inr ⟨p, hq.symm⟩)))
  have hoffS' : ∀ p, y.inclSource p ∈ offIn y := fun p q hq =>
    y.isClosedUp.inRim_of_mem_in (Or.inl ⟨p, hq.symm⟩)
  have hoffX' : ∀ p, y.inclBordism p ∈ offIn y := fun p q hq =>
    y.isClosedUp.inRim_of_mem_in (Or.inr (Or.inl ⟨p, hq.symm⟩))
  have hoffO' : ∀ p, y.inclOut p ∈ offIn y := fun p q hq =>
    y.isClosedUp.inRim_of_mem_in (Or.inr (Or.inr (Or.inl ⟨p, hq.symm⟩)))
  have hoffT' : ∀ p, y.inclTarget p ∈ offIn y := fun p q hq =>
    y.isClosedUp.inRim_of_mem_in (Or.inr (Or.inr (Or.inr ⟨p, hq.symm⟩)))
  refine ⟨β, γ, β₁, β₂, β₃, β₅, γ₁, γ₃, γ₄, γ₅, hrim, fun d hd d' hd' he => ?_,
    fun d hd d' hd' he => ?_, fun d hd e he hde => ?_, fun z => ?_⟩
  · exact GluedSpace.inl_injective haX haY
      ((hbβ d hd).symm.trans ((congrArg b he).trans (hbβ d' hd')))
  · exact GluedSpace.inr_injective haX haY
      ((hbγ d hd).symm.trans ((congrArg b he).trans (hbγ d' hd')))
  · obtain ⟨q, rfl, rfl⟩ := (GluedSpace.inl_eq_inr_iff haX haY).1
      ((hbβ d hd).symm.trans ((congrArg b hde).trans (hbγ e he)))
    exact ⟨q, hd q rfl, rfl, rfl⟩
  · rcases hV.eq_cases z with ⟨r, rfl⟩ | ⟨p, rfl⟩ | ⟨r, rfl⟩ | ⟨p, rfl⟩ | ⟨r, rfl⟩
    · rcases (hK.2.2.1.1.symm ▸ mem_univ r : r ∈ range k₁ ∪ range k₂) with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact Or.inl ⟨_, hoffS p, β₁ p⟩
      · exact Or.inr ⟨_, hoffS' p, γ₁ p⟩
    · exact Or.inl ⟨_, hoffI p, β₂ p⟩
    · rcases (hZs.2.2.1.1.symm ▸ mem_univ r : r ∈ range j ∪ range j') with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact Or.inl ⟨_, hoffX p, β₃ p⟩
      · exact Or.inr ⟨_, hoffX' p, γ₃ p⟩
    · exact Or.inr ⟨_, hoffO' p, γ₄ p⟩
    · rcases (hK'.2.2.1.1.symm ▸ mem_univ r : r ∈ range l₁ ∪ range l₂) with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact Or.inl ⟨_, hoffT p, β₅ p⟩
      · exact Or.inr ⟨_, hoffT' p, γ₅ p⟩

end BordismB.CSig

end
