/-
Comparisons with the formal complex as isomorphisms of complexes.
-/
import Canon.BarNatan.MovieMap
import Canon.Lemmas.BarNatan.ComplexOperation
import Canon.Lemmas.BarNatan.CubeOperation
import Canon.Lemmas.Export.LinkHom.FormalComparison
import Canon.Lemmas.FurtherTheory.RTDefect.MatFunctor

/-!
# Comparisons as isomorphisms of complexes

The functor that orients alternately is applied to the summands and the entries of the formal
Khovanov complex of a link diagram.  A comparison of the diagram is the same as an isomorphism from
the resulting complex to the disoriented complex that is made state by state, in degree zero.

## Main definitions

* `Export.alternatingComplex`: the formal complex, oriented alternately.
* `Export.FormalComparison.complexIso`: a comparison as an isomorphism of complexes.

## Main results

* `Export.FormalComparison.complexIso_hom_f_self`, `complexIso_hom_f_of_ne`: its entries.
* `Export.existsUnique_complexIso_eq`: every isomorphism of this kind is that of one comparison.
-/

noncomputable section

open CategoryTheory BarNatan ClarkMorrisonWalker Sum FurtherTheory.RTDefect

namespace Export

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- An additive functor is additive on formal direct sums. -/
instance matFunctor_additive {C D : Type*} [Category C] [Preadditive C] [Category D]
    [Preadditive D] (F : C ⥤ D) [F.Additive] : (matFunctor F).Additive where
  map_add := funext fun _ => funext fun _ => F.map_add

/-- The functor that orients alternately is additive. -/
instance alternatingFunctor_additive : (alternatingFunctor R ω).Additive :=
  LinkHom.seamlessDotl_additive R ω

/-- The formal complex of a diagram, carried by the functor that orients alternately. -/
abbrev alternatingComplex (X : OrientedTangleDiagram []) (so : LinearOrder X.State) :
    CochainComplex (Mat_ (DisCob R ω)) ℤ :=
  ((matFunctor (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder so)).obj

variable {R ω} {X : OrientedTangleDiagram []} (so : LinearOrder X.State)

/-- The height of a state is its number of `1`-smoothings less the negative crossings. -/
theorem stateHeight_eq_sub (s : X.State) :
    X.toCode.1.stateHeight X.toCode.2 s = (cubeHeight s : ℤ) - X.numNegative := by
  have hsign : ∀ c, X.toCode.1.sign X.toCode.2 c = X.sign c := fun c => by
    have hodd : X.toCode.1.oddOver c = X.oddOver c := Bool.true_beq _
    unfold Diagram.PD.sign
    rw [hodd]
    rfl
  unfold Diagram.PD.stateHeight cubeHeight OrientedTangleDiagram.numNegative
  rw [Finset.sum_sub_distrib, Finset.card_filter, Finset.card_filter]
  push_cast
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun c _ => ?_)
  rcases (show X.sign c = 1 ∨ X.sign c = -1 by unfold OrientedTangleDiagram.sign; split <;> simp)
    with e | e <;> simp [hsign, e]

/-- A state is in the layer of the cube that lies in its height. -/
theorem mem_cubeLayer_iff_stateHeight {s : X.State} {r : ℤ} :
    s ∈ cubeLayer X.Crossing X.numNegative r ↔ X.toCode.1.stateHeight X.toCode.2 s = r :=
  (mem_cubeLayer_iff _ _ _).trans (by rw [stateHeight_eq_sub, sub_eq_iff_eq_add])

/-- The state of a summand of the formal complex. -/
def summandState (r : ℤ) (a : ((alternatingComplex R ω X so).X r).ι) :
    X.toCode.1.StateLayer X.toCode.2 r :=
  ⟨cubeVertex so X.numNegative r a, mem_cubeLayer_iff_stateHeight.1 (cubeVertex_mem so _ r a)⟩

/-- In each degree the summands of the formal complex are the states of this height. -/
theorem summandState_bijective (r : ℤ) :
    Function.Bijective (summandState (R := R) (ω := ω) so r) := by
  refine ⟨fun a b h => ?_, fun s => ?_⟩
  · have h' : (summandState so r a).1 = (summandState so r b).1 := by rw [h]
    exact cubeVertex_injective so X.numNegative r h'
  · obtain ⟨a, ha⟩ := exists_cubeVertex_eq so X.numNegative r s.1
      (mem_cubeLayer_iff_stateHeight.2 s.2)
    exact ⟨a, Subtype.ext ha⟩

/-- The summands of the two complexes in one degree belong to the same states. -/
def summandEquiv (r : ℤ) : ((alternatingComplex R ω X so).X r).ι ≃ ((recordComplex R ω X).X r).ι :=
  Equiv.ofBijective (summandState so r) (summandState_bijective so r)

/-- The differential of the formal complex. -/
theorem khovanovBracket_d (r : ℤ) : (khovanovBracket X Fin.instLinearOrder so).obj.d r (r + 1) =
    cubeD X.cubeFreeMap Fin.instLinearOrder so X.numNegative r :=
  CochainComplex.of_d _ _ _

/-- The differential of the formal complex, oriented alternately. -/
theorem alternatingComplex_d (r : ℤ) (a : ((alternatingComplex R ω X so).X r).ι)
    (b : ((alternatingComplex R ω X so).X (r + 1)).ι) :
    (alternatingComplex R ω X so).d r (r + 1) a b =
      (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map ((Cob3l.quotient 0).map
        (cubeEdge X.cubeFreeMap Fin.instLinearOrder (summandState so r a).1
          (summandState so (r + 1) b).1)) := by
  show (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map ((Cob3l.quotient 0).map
    ((khovanovBracket X Fin.instLinearOrder so).obj.d r (r + 1) a b)) = _
  rw [khovanovBracket_d]
  rfl

namespace FormalComparison

/-- **A comparison is an isomorphism of complexes**, from the formal complex of the diagram, carried
by the functor that orients alternately, to its disoriented complex. -/
def complexIso (κ : FormalComparison R ω X) :
    alternatingComplex R ω X so ≅ recordComplex R ω X :=
  complexIsoOfEquiv (summandEquiv so) (fun r a => κ.iso (summandState so r a).1) fun r a b => by
    have hd : (recordComplex R ω X).d r (r + 1) = X.toCode.1.cubeDifferential X.toCode.2 R ω r :=
      CochainComplex.of_d _ _ _
    rw [alternatingComplex_d, hd]
    exact κ.comm_all _ _

/-- At a state the isomorphism is that of the comparison. -/
theorem complexIso_hom_f_self (κ : FormalComparison R ω X) (r : ℤ) (a) :
    (κ.complexIso so).hom.f r a (summandEquiv so r a) = (κ.iso (summandState so r a).1).hom :=
  matIsoOfEquiv_hom_apply (summandEquiv (R := R) (ω := ω) so r)
    (fun a => κ.iso (summandState so r a).1) a

/-- Between two states the isomorphism has no entry. -/
theorem complexIso_hom_f_of_ne (κ : FormalComparison R ω X) (r : ℤ) (a b)
    (h : summandEquiv so r a ≠ b) : (κ.complexIso so).hom.f r a b = 0 :=
  matIsoOfEquiv_hom_apply_of_ne (summandEquiv (R := R) (ω := ω) so r)
    (fun a => κ.iso (summandState so r a).1) a b h

/-- Its inverse has the inverses as entries. -/
theorem complexIso_inv_f_self (κ : FormalComparison R ω X) (r : ℤ) (a) :
    (κ.complexIso so).inv.f r (summandEquiv so r a) a = (κ.iso (summandState so r a).1).inv :=
  matOfMapInv_apply (summandEquiv (R := R) (ω := ω) so r)
    (fun a => (κ.iso (summandState so r a).1).inv) a

/-- Between two states its inverse has no entry. -/
theorem complexIso_inv_f_of_ne (κ : FormalComparison R ω X) (r : ℤ) (a b)
    (h : summandEquiv so r a ≠ b) : (κ.complexIso so).inv.f r b a = 0 :=
  matOfMapInv_apply_of_ne (summandEquiv (R := R) (ω := ω) so r)
    (fun a => (κ.iso (summandState so r a).1).inv) a b h

/-- Comparisons with the same isomorphisms are equal. -/
theorem ext_hom : ∀ {κ κ' : FormalComparison R ω X}, (∀ s, (κ.iso s).hom = (κ'.iso s).hom) →
    κ = κ'
  | ⟨i, _, _, _⟩, ⟨i', _, _, _⟩, h => by
    obtain rfl : i = i' := funext fun s => Iso.ext (h s)
    rfl

end FormalComparison

/-- The states, each as the state of one summand. -/
def allSummands : (Σ r, ((alternatingComplex R ω X so).X r).ι) ≃ X.State :=
  Equiv.ofBijective (fun p => (summandState so p.1 p.2).1) ⟨fun ⟨r, a⟩ ⟨r', a'⟩ h => by
    have h' : (summandState so r a).1 = (summandState so r' a').1 := h
    obtain rfl : r = r' :=
      (summandState so r a).2.symm.trans ((congrArg _ h').trans (summandState so r' a').2)
    rw [(summandState_bijective so r).1 (Subtype.ext h')], fun s => by
    obtain ⟨a, ha⟩ := (summandState_bijective (R := R) (ω := ω) so _).2 ⟨s, rfl⟩
    exact ⟨⟨_, a⟩, congrArg Subtype.val ha⟩⟩

/-- **Every isomorphism of the complexes that is made state by state, in degree zero, is that of one
comparison.** -/
theorem existsUnique_complexIso_eq (e : alternatingComplex R ω X so ≅ recordComplex R ω X)
    (hne : ∀ r a b, summandEquiv so r a ≠ b → e.hom.f r a b = 0)
    (hdeg : ∀ r a, e.hom.f r a (summandEquiv so r a) ∈ DisCob.ofDegree R ω 0 _ _)
    (hdeg' : ∀ r a, e.inv.f r (summandEquiv so r a) a ∈ DisCob.ofDegree R ω 0 _ _) :
    ∃! κ : FormalComparison R ω X, κ.complexIso so = e := by
  have h₁ : ∀ r a, e.hom.f r a (summandEquiv so r a) ≫ e.inv.f r (summandEquiv so r a) a = 𝟙 _ := by
    intro r a
    have h : (e.hom.f r ≫ e.inv.f r) a a = (𝟙 ((alternatingComplex R ω X so).X r) : _ ⟶ _) a a :=
      congrFun (congrFun (congrArg (fun f => f.f r) e.hom_inv_id) a) a
    rw [Mat_.comp_apply, Mat_.id_apply_self] at h
    rw [← h]
    symm
    refine Fintype.sum_eq_single (summandEquiv so r a) fun b hb => ?_
    rw [hne r a b hb.symm, Limits.zero_comp]
  have h₂ : ∀ r a, e.inv.f r (summandEquiv so r a) a ≫ e.hom.f r a (summandEquiv so r a) = 𝟙 _ := by
    intro r a
    have h : (e.inv.f r ≫ e.hom.f r) (summandEquiv so r a) (summandEquiv so r a) =
        (𝟙 ((recordComplex R ω X).X r) : _ ⟶ _) (summandEquiv so r a) (summandEquiv so r a) :=
      congrFun (congrFun (congrArg (fun f => f.f r) e.inv_hom_id) _) _
    rw [Mat_.comp_apply, Mat_.id_apply_self] at h
    rw [← h]
    symm
    refine Fintype.sum_eq_single a fun b hb => ?_
    rw [hne r b _ fun h => hb ((summandEquiv so r).injective h), Limits.comp_zero]
  let P : X.State → Type 1 := fun s =>
    (DisCob.of (DisorientedSmoothing.ofCircles (X.smoothing s).Loop) : DisCob R ω) ≅
      stateObject R ω X s
  let j : ∀ p, P (allSummands (R := R) (ω := ω) so p) := fun p =>
    { hom := e.hom.f p.1 p.2 (summandEquiv so p.1 p.2)
      inv := e.inv.f p.1 (summandEquiv so p.1 p.2) p.2
      hom_inv_id := h₁ p.1 p.2
      inv_hom_id := h₂ p.1 p.2 }
  let i : ∀ s, P s := Equiv.piCongrLeft P (allSummands so) j
  have hi : ∀ p, i (allSummands so p) = j p := Equiv.piCongrLeft_apply_apply P (allSummands so) j
  have hcomm : ∀ s t : X.State, IsCubeEdge s t →
      (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map ((Cob3l.quotient 0).map
        (cubeEdge X.cubeFreeMap Fin.instLinearOrder s t)) ≫ (i t).hom =
      (i s).hom ≫ X.toCode.1.edgeMap X.toCode.2 R ω s t := by
    intro s t h
    obtain ⟨⟨r, a⟩, rfl⟩ := (allSummands (R := R) (ω := ω) so).surjective s
    obtain ⟨⟨r', b⟩, rfl⟩ := (allSummands (R := R) (ω := ω) so).surjective t
    obtain rfl : r' = r + 1 := by
      have h₁ : (cubeHeight (allSummands so ⟨r, a⟩) : ℤ) - X.numNegative = r :=
        (stateHeight_eq_sub _).symm.trans (summandState so r a).2
      have h₂ : (cubeHeight (allSummands so ⟨r', b⟩) : ℤ) - X.numNegative = r' :=
        (stateHeight_eq_sub _).symm.trans (summandState so r' b).2
      have h₃ := h.2
      omega
    rw [hi, hi]
    have hd : (recordComplex R ω X).d r (r + 1) = X.toCode.1.cubeDifferential X.toCode.2 R ω r :=
      CochainComplex.of_d _ _ _
    have hc : (e.hom.f r ≫ (recordComplex R ω X).d r (r + 1)) a (summandEquiv so (r + 1) b) =
        ((alternatingComplex R ω X so).d r (r + 1) ≫ e.hom.f (r + 1)) a
          (summandEquiv so (r + 1) b) :=
      congrFun (congrFun (e.hom.comm r (r + 1)) a) _
    rw [Mat_.comp_apply, Mat_.comp_apply, Fintype.sum_eq_single (summandEquiv so r a)
      fun c hcne => by rw [hne r a c hcne.symm, Limits.zero_comp], Fintype.sum_eq_single b
      fun c hcne => by
        rw [hne (r + 1) c _ fun h => hcne ((summandEquiv so (r + 1)).injective h),
          Limits.comp_zero], alternatingComplex_d, hd] at hc
    exact hc.symm
  refine ⟨⟨i, ?_, ?_, hcomm⟩, ?_, fun κ hκ => ?_⟩
  · intro s
    obtain ⟨p, rfl⟩ := (allSummands (R := R) (ω := ω) so).surjective s
    rw [hi]
    exact hdeg p.1 p.2
  · intro s
    obtain ⟨p, rfl⟩ := (allSummands (R := R) (ω := ω) so).surjective s
    rw [hi]
    exact hdeg' p.1 p.2
  · ext r a b
    by_cases h : summandEquiv so r a = b
    · subst h
      exact (FormalComparison.complexIso_hom_f_self so _ r a).trans (congrArg Iso.hom (hi ⟨r, a⟩))
    · exact (FormalComparison.complexIso_hom_f_of_ne so _ r a b h).trans (hne r a b h).symm
  · refine FormalComparison.ext_hom fun s => ?_
    obtain ⟨p, rfl⟩ := (allSummands (R := R) (ω := ω) so).surjective s
    subst hκ
    refine Eq.trans ?_ (congrArg Iso.hom (hi p)).symm
    exact (κ.complexIso_hom_f_self so p.1 p.2).symm

end Export
