/-
Complexes of foams of ladders with crossings.
-/
import Canon.Diagram.Basic
import Canon.FoamCategories.ComplexComposite
import Canon.FoamCategories.RickardComplex
import Canon.FoamCategories.Sl2.LinkDiagram
import Canon.FoamCategories.Sl2.ParameterQuotient
import Canon.FoamCategories.Sl2.SkewHoweRepresentation.Foamation
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweZero
import Mathlib.Algebra.Homology.Additive
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Defs

/-!
# Complexes of foams of ladders with crossings

The foamation 2-functor followed by the quotient by the parameter sends a divided power to a complex
in one degree and the Rickard complexes `T_i^{±1} 1_λ` to bounded complexes of ladders and foams.
The complex of a composite is the horizontal composite of these.

Lauda, Queffelec and Rose give complexes to the crossings of two strands that run the same way and
obtain every other crossing by turning one of these with a cup and a cap.  A letter `T_i^{±1}` whose
two strands run opposite ways is the turned crossing with the other letter, with both gradings moved
by one; `FoamCat.Sl2.turnShift` adds these moves up.

* `FoamCat.Sl2.weight ℓ`, `FoamCat.Sl2.total ℓ`: the weight and the sum of a sequence of labels.
* `FoamCat.Sl2.foamationZero N`: the foamation with the parameter set equal to zero.
* `FoamCat.Sl2.rickardStep`: the Rickard complex of `U̇_Q(sl_m)` at a step.
* `FoamCat.Sl2.Letter.complex`: the complex of one factor.
* `FoamCat.Sl2.wordComplex`: the complex `C(D)` of a composite.
* `FoamCat.Sl2.linkComplex`: the complex of an oriented link diagram that a composite draws.
-/

open CategoryTheory Bicategory Limits PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {N : ℕ}

/-- The weight of a sequence of labels: the differences `λ_i = a_{i+1} - a_i` of neighbours, where
`a_1, …, a_m` are the labels from the last to the first. -/
def weight (ℓ : Labels m) (i : Fin (m - 1)) : ℤ := Step.gap ((1, i.rev) : Step m) ℓ

/-- The sum of the labels. -/
def total (ℓ : Labels m) : ℕ := ∑ j, (ℓ j : ℕ)

/-- A sequence has its weight, read from the last label to the first. -/
theorem hasWeight_weight {ℓ : Labels m} (h : total ℓ = N) : HasWeight N (weight ℓ ∘ Fin.rev) ℓ :=
  ⟨h, fun i => congrArg (fun j => Step.gap ((1, j) : Step m) ℓ) (Fin.rev_rev i).symm⟩

/-- The weight of a sequence gives the sequence back. -/
theorem ofWeight_weight {ℓ : Labels m} (h : total ℓ = N) :
    ofWeight N (weight ℓ ∘ Fin.rev) = some ℓ :=
  ofWeight_eq_some_iff.2 (hasWeight_weight h)

/-- The node of categorified quantum `sl_m` between the two uprights of a step. The source numbers
nodes and uprights from the other end. -/
abbrev Step.node (a : Step m) : Fin (m - 1) := a.2.rev

/-- The weight to which a factor takes a weight: a divided power adds a multiple of a root, a
Rickard complex reflects. -/
def Letter.weightAct : Letter m → (Fin (m - 1) → ℤ) → Fin (m - 1) → ℤ
  | .rung l, lam =>
    lam + QuantumGroup.Udot.wtDiv (slRoot m) [(l.step.1, l.step.node, l.label)]
  | .crossing a, lam => lam - slCoroot m a.node lam • slRoot m a.node

/-- A factor takes the weight of a sequence to that of its image. -/
theorem Letter.ofWeight_weightAct (L : Letter m) {ℓ ℓ' : Labels m} (hN : total ℓ = N)
    (h : L.act (some ℓ) = some ℓ') :
    ofWeight N (L.weightAct (weight ℓ) ∘ Fin.rev) = some ℓ' := by
  have hw := hasWeight_weight hN
  have hr (i : Fin (m - 1)) : slRoot m i.rev ∘ Fin.rev = slRoot m i :=
    funext (FurtherTheory.NodeReversal.slRoot_rev i)
  refine ofWeight_eq_some_iff.2 ?_
  cases L with
  | rung l =>
    convert hw.rung h using 1
    funext j
    simp [Letter.weightAct, QuantumGroup.Udot.wtDiv, ← hr l.step.2]
  | crossing a =>
    obtain rfl := Option.some.inj h
    convert hw.swap a using 1
    funext j
    simp [Letter.weightAct, slCoroot, ← hr a.2]

/-- The Rickard complex of `U̇_Q(sl_m)` over a weight `λ`: the complex `T_i 1_λ` for `(1, i)` and
its inverse `T_i⁻¹ 1_λ` for `(-1, i)`, both to the reflected weight `λ - λ_i α_i`. -/
def rickardStep (a : ℤˣ × Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    CochainComplex (UdotSl.obj m lam ⟶
      UdotSl.obj m (lam - slCoroot m a.2 lam • slRoot m a.2)) ℤ :=
  if a.1 = 1 then
    (rickardComplex ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) (QuantumGroup.glCartan m)
      (fun _ _ => rfl) (fun j => by simp [slQ]) slQ_isWeightedHomogeneous a.2 lam :)
  else
    (rickardComplexInv ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) (QuantumGroup.glCartan m)
      (fun _ _ => rfl) (fun j => by simp [slQ]) slQ_isWeightedHomogeneous a.2 lam :)

/-- A 1-morphism goes to zero under the foamation if none of the ladders of its words avoids the
zero object. -/
theorem isZero_foamation_map (N : ℕ) {a b : UdotSl ℤ m} (P : a ⟶ b)
    (h : ∀ p : P.X.ι, wordAct Rung.act (ladderOf true (wordOf P.X p)) (regionLabels N a) = none) :
    IsZero ((foamation N).1.map P) := by
  have : IsEmpty (LadderIndex N P.X) := ⟨fun p => p.2 (h p.1)⟩
  have hz : imageInclusion N P = 0 := by
    funext p q
    exact this.elim q
  rw [IsZero.iff_id_eq_zero]
  exact (splitting N P).incl_proj.symm.trans
    ((congrArg (· ≫ imageProjection N P) hz).trans zero_comp)

/-- The terms of the Rickard complexes in degrees outside `-2, …, 2` go to zero. -/
theorem isZero_foamation_rickard (a : ℤˣ × Fin (m - 1)) {lam : Fin (m - 1) → ℤ} {ℓ : Labels m}
    (hℓ : ofWeight N (lam ∘ Fin.rev) = some ℓ) (p : ℤ) (hp : p < -2 ∨ 2 < p) :
    IsZero ((foamation N).1.map ((rickardStep a lam).X p)) := by
  obtain ⟨e, i⟩ := a
  have key : ∀ (ε : ℤˣ) (a b : ℕ) hab (t : ℤ), 3 ≤ b →
      IsZero ((foamation N).1.map (blocksObj ℤ (slRoot m) (slCoroot m) (slQ ℤ m)
        (slBubble ℤ m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun j => by simp [slQ])
        slQ_isWeightedHomogeneous ε i lam a b hab t :)) := fun ε a b hab t hb =>
    isZero_foamation_map N _ fun _ => by
      change wordAct Rung.act (ladderOf true (KacMoody.plainWord (twoBlock ε i a b)))
        (ofWeight N (lam ∘ Fin.rev)) = none
      rw [hℓ, plainWord_twoBlock]
      simpa [nodeFrom] using wordAct_blocks_eq_none ℓ (ε, i.rev) (-ε, i.rev) a b hb
  have hz : IsZero ((foamation N).1.map (reflectZero ℤ (slRoot m) (slCoroot m) (slQ ℤ m)
      (slBubble ℤ m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun j => by simp [slQ])
      slQ_isWeightedHomogeneous i lam :)) := isZero_foamation_map N _ fun p => p.elim
  by_cases he : e = 1
  · rw [show rickardStep (e, i) lam = _ from if_pos he]
    rcases p with s | s
    · refine key _ _ _ (rickardSign_mul _ s) _ ?_
      simp only [Int.ofNat_eq_natCast] at hp
      omega
    · exact hz
  · rw [show rickardStep (e, i) lam = _ from if_neg he]
    rcases p with (_ | s) | s
    · simp only [Int.ofNat_eq_natCast] at hp
      omega
    · exact hz
    · refine key _ _ _ (rickardInvSign_mul _ (s + 1)) _ ?_
      simp only [Int.negSucc_eq] at hp
      omega

/-- The 2-functor `Φ_N^0` from `U̇_Q(sl_m)`: the foamation for the sum of labels `N`, followed by
the quotient by the parameter. -/
def foamationZero (N : ℕ) : Pseudofunctor (UdotSl ℤ m) (FoamZero m) :=
  (foamation N).1.comp (Foam.toZero m)

/-- The extension to formal sums of an additive pseudofunctor is additive. -/
theorem formalSumsPseudofunctor_additive {B C : Type} [Bicategory.{0, 0} B] [Bicategory.{0, 0} C]
    [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] [∀ a b : C, Preadditive (a ⟶ b)] [Grading C]
    (F : Pseudofunctor (Shifted B) (Shifted C))
    (h : ∀ {a b : Shifted B} {f g : a ⟶ b} (η θ : f ⟶ g),
      F.map₂ (η + θ) = F.map₂ η + F.map₂ θ)
    (a b : FormalSums (Shifted B)) : ((formalSumsPseudofunctor F h).mapFunctor a b).Additive :=
  ⟨fun {_ _ η θ} => Mat_.hom_ext _ _ fun i j => h (η i j) (θ i j)⟩

/-- The quotient is additive on 2-morphisms. -/
theorem Foam.toZero_mapFunctor_additive (a b : Foam m) :
    ((Foam.toZero m).mapFunctor a b).Additive :=
  formalSumsPseudofunctor_additive (FoamDiagrams.toZeroShifted m)
    (fun η θ => Subtype.ext (FoamDiagrams.toZero_map₂_add m η.1 θ.1)) a b

/-- The functor `Φ_N^0` on the 1-morphisms from `λ` to `μ`, between the sequences of labels `x`, `y`
of the two weights. -/
def imageZero (N : ℕ) (lam mu : Fin (m - 1) → ℤ) {x y : Option (Labels m)}
    (hx : ofWeight N (lam ∘ Fin.rev) = x) (hy : ofWeight N (mu ∘ Fin.rev) = y) :
    (UdotSl.obj m lam ⟶ UdotSl.obj m mu) ⥤ (FoamZero.obj m x ⟶ FoamZero.obj m y) :=
  (foamationZero N).mapFunctor _ _ ⋙
    homCongr (congrArg (FoamZero.obj m) hx) (congrArg (FoamZero.obj m) hy)

section Image

variable (lam mu : Fin (m - 1) → ℤ) {x y : Option (Labels m)} (hx : ofWeight N (lam ∘ Fin.rev) = x)
  (hy : ofWeight N (mu ∘ Fin.rev) = y)

/-- `Φ_N^0` is additive on 2-morphisms. -/
theorem imageZero_additive : (imageZero N lam mu hx hy).Additive := by
  subst hx hy
  exact ⟨fun {_ _ η θ} => (congrArg (Foam.toZero m).map₂
    (((foamation N).2.additive _ _).map_add (f := η) (g := θ))).trans
      (Foam.toZero_mapFunctor_additive _ _).map_add⟩

/-- What the foamation sends to zero, `Φ_N^0` sends to zero. -/
theorem isZero_imageZero (X : UdotSl.obj m lam ⟶ UdotSl.obj m mu)
    (hX : IsZero ((foamation N).1.map X)) : IsZero ((imageZero N lam mu hx hy).obj X) := by
  subst hx hy
  have := Foam.toZero_mapFunctor_additive (Foam.obj m (ofWeight N (lam ∘ Fin.rev)))
    (Foam.obj m (ofWeight N (mu ∘ Fin.rev)))
  exact ((Foam.toZero m).mapFunctor (Foam.obj m (ofWeight N (lam ∘ Fin.rev)))
    (Foam.obj m (ofWeight N (mu ∘ Fin.rev)))).map_isZero hX

end Image

/-- The complex of a factor between the two sequences that it joins, at parameter zero: the image
under `Φ_N^0`, with `N` the sum of the labels and `λ` the weight below, of

* the divided power for a rung, as a complex in degree `0`,
* the Rickard complex `T_i 1_λ` for a positive crossing and `T_i⁻¹ 1_λ` for a negative one.

No shift is added: over uprights labelled `1`, `1` the identity web has degree zero.

See more: lqr-khovanov-homology-skew p.145
See more: lqr-khovanov-homology-skew p.160
See more: lqr-khovanov-homology-skew p.166
Convention: crossings are images under the foamation, unshifted (p.145); other 2-representations with its values (p.166) agree; a cup, cap or braiding with `0` or `2` is a rung in degree `0` (p.158); uprights from the back, `a_m` to `a_1`; parameter `0` (p.160); factors between valid sequences only. -/
def Letter.complex : ∀ (L : Letter m) {ℓ ℓ' : Labels m}, L.act (some ℓ) = some ℓ' →
      CochainComplex (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ')) ℤ
  | .rung l, ℓ, ℓ', h =>
    haveI : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ')) :=
      hasZeroObject_of_hasFiniteBiproducts _
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      ((imageZero (total ℓ) (weight ℓ) _ (ofWeight_weight rfl)
        (Letter.ofWeight_weightAct (.rung l) rfl h)).obj
        (UdotSl.dividedPower [(l.step.1, l.step.node, l.label)] (weight ℓ) _ rfl))
  | .crossing a, ℓ, _, h =>
    let G := imageZero (total ℓ) (weight ℓ)
      (weight ℓ - slCoroot m a.node (weight ℓ) • slRoot m a.node) (ofWeight_weight rfl)
      (Letter.ofWeight_weightAct (.crossing a) rfl h)
    haveI : G.Additive := imageZero_additive _ _ _ _
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (rickardStep (a.1, a.node) (weight ℓ))

/-- The complex of a factor is bounded. -/
theorem Letter.complex_isBounded : ∀ (L : Letter m) {ℓ ℓ' : Labels m}
    (h : L.act (some ℓ) = some ℓ'), (L.complex h).IsBounded
  | .rung _, _, _, _ => isBounded_single _ _
  | .crossing a, ℓ, ℓ', h =>
    (Set.finite_Icc (-2 : ℤ) 2).subset fun p hp => by
      by_contra hout
      have hout' : p < -2 ∨ 2 < p := by simp only [Set.mem_Icc] at hout; omega
      exact hp (isZero_imageZero (weight ℓ)
        (weight ℓ - slCoroot m a.node (weight ℓ) • slRoot m a.node) (ofWeight_weight rfl)
        (Letter.ofWeight_weightAct (.crossing a) rfl h) _
        (isZero_foamation_rickard (a.1, a.node) (ofWeight_weight (ℓ := ℓ) rfl) p hout'))

/-- The complex `C(D) = Φ_N^0(D)` of a composite `D` from `ℓ` to `ℓ'`, with `N` the sum of the
labels: the horizontal composite of the complexes of its factors. -/
def wordComplex {ℓ : Labels m} : ∀ (w : List (Letter m)) {ℓ' : Labels m},
      wordAct Letter.act w (some ℓ) = some ℓ' →
        BoundedHomComplex (FoamZero.obj m (some ℓ)) (FoamZero.obj m (some ℓ'))
  | [], ℓ', h => Option.some.inj h ▸ identityComplex (FoamZero.obj m (some ℓ))
  | L :: w, ℓ', h =>
    have hsome : (wordAct Letter.act w (some ℓ)).isSome := by
      rcases hv : wordAct Letter.act w (some ℓ) with _ | μ
      · rw [wordAct_cons, hv] at h
        cases L <;> simp [Letter.act] at h
      · rfl
    have hv : wordAct Letter.act w (some ℓ) = some ((wordAct Letter.act w (some ℓ)).get hsome) :=
      (Option.some_get hsome).symm
    hcompComplex (wordComplex w hv)
      ⟨L.complex (by rw [← hv]; exact h), L.complex_isBounded _⟩

/-- The translation `x ↦ x{t}` of the 1-morphisms of `FoamZero m`, the source's factor `q^(-t)`. -/
def FoamZero.shift (a b : FoamZero m) (t : ℤ) : (a ⟶ b) ⥤ (a ⟶ b) :=
  (Shifted.translation (FormalSums.as (C := Shifted (FoamZeroDiagrams m)) a)
    (FormalSums.as (C := Shifted (FoamZeroDiagrams m)) b) t).mapMat_

/-- Translation is additive on 2-morphisms. -/
instance FoamZero.shift_additive (a b : FoamZero m) (t : ℤ) : (FoamZero.shift a b t).Additive :=
  ⟨Mat_.hom_ext _ _ fun _ _ => (Shifted.translation _ _ t).map_add⟩

/-- By how much both gradings of the complex of a composite move when each of its crossings is
read as a crossing of two strands that run the same way, turned where the orientation needs it:
the number of crossings `T_i⁻¹` of the diagram less the number of its negative crossings. Each
crossing of strands that run the same way adds `0`, each other one adds its sign. -/
def turnShift (ℓ : Labels m) (w : List (Letter m)) (o : (linkDiagram ℓ w).Orientation) : ℤ :=
  ((linkRows (some ℓ) w).flatten.count Diagram.Elementary.crossNeg : ℤ) -
    ((Finset.univ.filter fun c : (linkDiagram ℓ w).Crossing =>
      (linkDiagram ℓ w).sign o c = -1).card : ℤ)

/-- A complex of 1-morphisms multiplied by `q ^ n` and moved up by `n` in the homological degree. -/
def moveUp {a b : FoamZero m} (K : BoundedHomComplex a b) (n : ℤ) : BoundedHomComplex a b :=
  shiftHomComplex ⟨((FoamZero.shift a b (-n)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1,
    K.2.subset fun _ hi h => hi ((FoamZero.shift a b (-n)).map_isZero h)⟩ (-n)

/-- The complex of webs `⟦L⟧₂` of an oriented link diagram `L` drawn by a composite `D` from `ℓ` to
itself, for `ℓ` without a label `1`, so that no strand of `D` ends on the boundary and `L` is a
diagram of a link.  Up to homotopy it is an invariant of the framed link; it is not yet multiplied
by `q` to the writhe.  The crossings of `L` whose two strands run the same way have the complexes of
`T_i^{±1}`, and every other crossing is one of these turned with a cup and a cap.  So it is the
horizontal composite of the complexes of the letters of `D`, moved up by the turning shift in both
gradings.

See more: lqr-khovanov-homology-skew p.157
See more: lqr-khovanov-homology-skew p.160
See more: lqr-khovanov-homology-skew p.47
Convention: this is `⟦L⟧₂` of p.159, for framed links, without `q^w`; words draw Morse diagrams (caps, cups, `β` are rungs); an antiparallel crossing of sign `ε` is its letter's complex times `q^ε`, `ε` degrees up: p.159's turned crossing; uprights from the back; any ends `ℓ` without `1`; parameter `0` (p.160). -/
def linkComplex {ℓ : Labels m} (_hℓ : IsClosedLabels ℓ) (w : List (Letter m))
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) (o : (linkDiagram ℓ w).Orientation) :
    BoundedHomComplex (FoamZero.obj m (some ℓ)) (FoamZero.obj m (some ℓ)) :=
  moveUp (wordComplex w hw) (turnShift ℓ w o)

end FoamCat.Sl2

end
