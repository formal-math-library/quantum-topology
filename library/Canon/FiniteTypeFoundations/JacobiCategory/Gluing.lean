import Canon.FiniteTypeFoundations.JacobiCategory.Space
import Canon.Jacobi.Contract
import Canon.Lemmas.Jacobi.GlueMap
import Canon.Lemmas.LMO.GlueGraft
import Canon.Lemmas.Jacobi.FullOpenSpace
import Canon.Lemmas.Jacobi.Triangle

/-!
# Gluing the legs of some colours

For sets of colours `C`, `C'` and a set `S` of colours to be glued, the pairing `⟨E, D⟩_S` of
Cheptea, Habiro and Massuyeau sums over all ways of gluing the legs of `E` with colours in `S`
to those of `D` bijectively, colour by colour. It is defined on diagrams, and on series with an
explicit bound on the degrees that can contribute, which is exact when one of the two series is
substantial in `S`.

## Main definitions

* `DiagramSpace.ColourBijection c d`: the ways of gluing two coloured families of legs.
* `DiagramSpace.pairing k C C' S`: the pairing on diagrams.
* `JacobiSeries.pairing k C C' S`: the pairing on series.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

variable (k : Type u) [CommRing k] {C C' S : Type}

namespace DiagramSpace

/-- The legs, among those coloured by `c`, whose colour is to be glued. -/
abbrev GlueLeg {L : Type} (c : L → C ⊕ S) : Type := {l : L // (c l).isRight}

/-- A way of gluing: a bijection between the legs of the two families whose colours are to be
glued that keeps the colour. -/
abbrev ColourBijection {L M : Type} (c : L → C ⊕ S) (d : M → C' ⊕ S) : Type :=
  {φ : GlueLeg c ≃ GlueLeg d // ∀ a : GlueLeg c, (d (φ a).1).getRight? = (c a.1).getRight?}

variable {k} {L M L' M' : Type} {c : L → C ⊕ S} {d : M → C' ⊕ S}

/-- The involution of the legs of both families that exchanges each glued leg with its partner
and fixes the other legs. -/
def ColourBijection.matching (φ : ColourBijection c d) : L ⊕ M → L ⊕ M
  | Sum.inl a => if h : (c a).isRight then Sum.inr (φ.1 ⟨a, h⟩).1 else Sum.inl a
  | Sum.inr b => if h : (d b).isRight then Sum.inl (φ.1.symm ⟨b, h⟩).1 else Sum.inr b

theorem ColourBijection.matching_matching (φ : ColourBijection c d) (x : L ⊕ M) :
    φ.matching (φ.matching x) = x := by
  rcases x with a | b
  · by_cases h : (c a).isRight
    · simp [ColourBijection.matching, h, (φ.1 ⟨a, h⟩).2]
    · simp [ColourBijection.matching, h]
  · by_cases h : (d b).isRight
    · simp [ColourBijection.matching, h, (φ.1.symm ⟨b, h⟩).2]
    · simp [ColourBijection.matching, h]

theorem ColourBijection.not_isRight_of_inl (φ : ColourBijection c d) {a : L}
    (h : φ.matching (Sum.inl a) = Sum.inl a) : ¬ (c a).isRight := fun hr => by
  simp [ColourBijection.matching, hr] at h

theorem ColourBijection.not_isRight_of_inr (φ : ColourBijection c d) {b : M}
    (h : φ.matching (Sum.inr b) = Sum.inr b) : ¬ (d b).isRight := fun hr => by
  simp [ColourBijection.matching, hr] at h

/-- The colours of the legs that are not glued. -/
def ColourBijection.colour (φ : ColourBijection c d) : {x : L ⊕ M // φ.matching x = x} → C ⊕ C'
  | ⟨Sum.inl a, h⟩ => Sum.inl ((c a).getLeft (Sum.not_isRight.mp (φ.not_isRight_of_inl h)))
  | ⟨Sum.inr b, h⟩ => Sum.inr ((d b).getLeft (Sum.not_isRight.mp (φ.not_isRight_of_inr h)))

section

variable [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

variable (k) in
/-- The class of the graph glued along one way of gluing; a circle without vertices gives zero. -/
def glueTerm (φ : ColourBijection c d) : Space k L →ₗ[k] Space k M →ₗ[k] DiagramSpace k (C ⊕ C') :=
  (Space.union k).compr₂
    ((ofSpace k φ.colour).comp (Space.contract k 0 φ.matching φ.matching_matching))

open Classical in
variable (k) in
/-- For two families `L`, `M` of legs coloured by `c` and `d`, the sum of all ways of gluing the
legs of `L` with colours in `S` bijectively to those of `M`, colour by colour, applied to
combinations of graphs on these legs. It is zero when no such bijection exists.

See more: chm-functorial-lmo-invariant p.16, chm-functorial-lmo-invariant p.21
Convention: the case `X = ∅` of the source's pairing on `A(C ∪ S)`, for graphs on legs `L`, `M`, before they are collected into one space; separate colour sets `C`, `C'`, the source's after a recolouring; a circle without vertices counts as zero, outside the source's domain, where one side is `S`-substantial. -/
def glueAll (c : L → C ⊕ S) (d : M → C' ⊕ S) :
    Space k L →ₗ[k] Space k M →ₗ[k] DiagramSpace k (C ⊕ C') :=
  ∑ φ : ColourBijection c d, glueTerm k φ

end

/-- The legs to be glued correspond under a renaming of the legs. -/
def glueLegEquiv (e : L ≃ L') (c : L' → C ⊕ S) : GlueLeg (c ∘ e) ≃ GlueLeg c :=
  e.subtypeEquiv fun _ => Iff.rfl

@[simp]
theorem glueLegEquiv_val (e : L ≃ L') (c : L' → C ⊕ S) (a : GlueLeg (c ∘ e)) :
    (glueLegEquiv e c a).1 = e a.1 := rfl

@[simp]
theorem glueLegEquiv_symm_val (e : L ≃ L') (c : L' → C ⊕ S) (a : GlueLeg c) :
    ((glueLegEquiv e c).symm a).1 = e.symm a.1 := rfl

/-- The ways of gluing correspond under renaming of the legs. -/
def ColourBijection.congr (e : L ≃ L') (f : M ≃ M') (c : L' → C ⊕ S) (d : M' → C' ⊕ S) :
    ColourBijection (c ∘ e) (d ∘ f) ≃ ColourBijection c d where
  toFun φ := ⟨((glueLegEquiv e c).symm.trans φ.1).trans (glueLegEquiv f d), fun a => by
    simpa using φ.2 ((glueLegEquiv e c).symm a)⟩
  invFun ψ := ⟨((glueLegEquiv e c).trans ψ.1).trans (glueLegEquiv f d).symm, fun a => by
    simpa using ψ.2 (glueLegEquiv e c a)⟩
  left_inv φ := Subtype.ext (Equiv.ext fun a => by simp)
  right_inv ψ := Subtype.ext (Equiv.ext fun a => by simp)

theorem glueAll_relabelLegs [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M] [Fintype L']
    [DecidableEq L'] [Fintype M'] [DecidableEq M'] (e : L ≃ L') (f : M ≃ M')
    (c : L' → C ⊕ S) (d : M' → C' ⊕ S) (x : Space k L) (y : Space k M) :
    glueAll k c d (Space.relabelLegs k e x) (Space.relabelLegs k f y) =
      glueAll k (c ∘ e) (d ∘ f) x y := by
  classical
  have hu : (Space.union k).compl₁₂ (Space.relabelLegs k e) (Space.relabelLegs k f) =
      (Space.union k).compr₂ (Space.relabelLegs k (Equiv.sumCongr e f)) :=
    Space.hom_ext fun n G => Space.hom_ext fun m H => by
      simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Space.relabelLegs_of,
        Space.union_of_of, Space.relabelLegs_cls]
      refine congrArg _ ((Diagram.sum_map G H (Diagram.legEquiv _ e) (Diagram.legEquiv _ f)).trans ?_)
      refine congrArg (fun z => (G.sum H).map z) ?_
      ext z; rcases z with ⟨v | v, i⟩ | l | l <;> rfl
  have hx := LinearMap.congr_fun₂ hu x y
  rw [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply] at hx
  simp only [glueAll, LinearMap.sum_apply]
  refine (Fintype.sum_equiv (ColourBijection.congr e f c d) _ _ fun φ => ?_).symm
  have hm : ∀ z, (ColourBijection.congr e f c d φ).matching (Equiv.sumCongr e f z) =
      Equiv.sumCongr e f (φ.matching z) := by
    rintro (a | b)
    · by_cases h : (c (e a)).isRight
      · have hs : (glueLegEquiv e c).symm ⟨e a, h⟩ = ⟨a, h⟩ := Subtype.ext (by simp)
        simp [ColourBijection.matching, ColourBijection.congr, h, hs]
      · simp [ColourBijection.matching, h]
    · by_cases h : (d (f b)).isRight
      · have hs : (glueLegEquiv f d).symm ⟨f b, h⟩ = ⟨b, h⟩ := Subtype.ext (by simp)
        simp [ColourBijection.matching, ColourBijection.congr, h, hs]
      · simp [ColourBijection.matching, h]
  simp only [glueTerm, LinearMap.compr₂_apply, LinearMap.comp_apply, hx]
  rw [Space.contract_relabelLegs k 0 (Equiv.sumCongr e f) φ.matching_matching
    (ColourBijection.congr e f c d φ).matching_matching hm, ofSpace_relabelLegs]
  refine congrArg (fun col => ofSpace k col _) (funext fun z => ?_)
  rcases z with ⟨a | b, h⟩ <;> rfl

variable (k C C' S) in
/-- The pairing `⟨E, D⟩_S` of diagrams: for `E` coloured by `C ⊕ S` and `D` coloured by `C' ⊕ S`
it is the sum, over all bijections between the `S`-coloured legs of `E` and those of `D` that keep
the colour, of the diagrams obtained by gluing these legs in pairs, on the colours `C ⊕ C'` of
the legs that remain. It is zero when the numbers of legs of some colour of `S` differ.

See more: chm-functorial-lmo-invariant p.16, chm-functorial-lmo-invariant p.21
Convention: the case `X = ∅` of the source, `A(C ∪ S)`, as in Theorem JMM and the composition of `ᵗˢA`; separate colour sets `C`, `C'`, the source's after a recolouring; a circle without vertices counts as zero, possible only when neither side is `S`-substantial, outside the source's domain. -/
def pairing : DiagramSpace k (C ⊕ S) →ₗ[k] DiagramSpace k (C' ⊕ S) →ₗ[k] DiagramSpace k (C ⊕ C') :=
  lift
    (fun L _ _ c => (lift (fun M _ _ d => (glueAll k c d).flip)
      (fun M M' _ _ _ _ f d y => LinearMap.ext fun x => by
        simpa [Space.relabelLegs_refl] using glueAll_relabelLegs (Equiv.refl L) f c d x y)).flip)
    (fun L L' _ _ _ _ e c x => hom_ext fun m M _ _ H d => by
      simp only [LinearMap.flip_apply, lift_of]
      simpa [Diagram.relabelLegs_refl] using glueAll_relabelLegs e (Equiv.refl M) c d x (H.cls k))

/-- On two diagrams the pairing is the sum over the ways of gluing of the glued diagrams. -/
theorem pairing_of_of {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M] [Fintype (ColourBijection c d)]
    (G : Diagram V L) (H : Diagram W M) :
    pairing k C C' S (of k G c) (of k H d) = ∑ φ : ColourBijection c d,
      (0 : k) ^ (G.sum H).glueLoops φ.matching • of k ((G.sum H).glue φ.matching
        ((G.sum H).glueValid_of_involutive φ.matching_matching)) φ.colour := by
  classical
  rw [pairing, lift_of, LinearMap.flip_apply, lift_of, LinearMap.flip_apply, glueAll,
    LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr (by congr!) fun φ _ => ?_
  rw [glueTerm, LinearMap.compr₂_apply, Space.union_cls_cls, LinearMap.comp_apply,
    Space.contract_cls, map_smul, ofSpace_cls]

/-- The projection onto the part of degree `n`. -/
def degreeProj (n : ℕ) : DiagramSpace k C →ₗ[k] DiagramSpace k C :=
  BasedSpace.degreeProj k (Empty.elim : Empty → Bool) C n

theorem degreeProj_mem (n : ℕ) (x : DiagramSpace k C) : degreeProj n x ∈ degreePart k C n := by
  induction x using BasedSpace.induction_on with
  | h0 => exact (map_zero (degreeProj (k := k) (C := C) n)).symm ▸ Submodule.zero_mem _
  | hadd a b ha hb =>
    exact (map_add (degreeProj (k := k) (C := C) n) a b).symm ▸ Submodule.add_mem _ ha hb
  | hsmul r a ha =>
    exact (map_smul (degreeProj (k := k) (C := C) n) r a).symm ▸ Submodule.smul_mem _ r ha
  | hof D =>
    show BasedSpace.degreeProj k _ C n (BasedSpace.of k _ C D) ∈ BasedSpace.degreePart k _ C n
    rw [BasedSpace.degreeProj_of]
    split_ifs with h
    · exact h ▸ BasedSpace.of_mem_degreePart D
    · exact Submodule.zero_mem _

end DiagramSpace

namespace JacobiSeries

variable (C C' S)

/-- The pairing `⟨x, y⟩_S` of series, extended bilinearly and continuously from diagrams: its term
of degree `n` is the degree-`n` part of the sum of the pairings of the terms of `x` and `y` of
degree at most `7 n`. When `x` or `y` is `S`-substantial no other term contributes, since a
diagram of degree `n` then comes from at most `6 n` glued pairs of legs.

See more: chm-functorial-lmo-invariant p.16, chm-functorial-lmo-invariant p.21
Convention: the case `X = ∅` of the source, `A(C ∪ S)`, as in Theorem JMM and the composition of `ᵗˢA`, with colour sets `C`, `C'` as for diagrams; the source needs one series `S`-substantial; otherwise the same finite sums are a default, keeping the map bilinear. -/
def pairing :
    JacobiSeries k (C ⊕ S) →ₗ[k] JacobiSeries k (C' ⊕ S) →ₗ[k] JacobiSeries k (C ⊕ C') :=
  LinearMap.mk₂ k
    (fun x y => GradedCompletion.mk _ fun n => ⟨DiagramSpace.degreeProj n
      (∑ i ∈ Finset.range (7 * n + 1), ∑ j ∈ Finset.range (7 * n + 1),
        DiagramSpace.pairing k C C' S (GradedCompletion.component _ i x)
          (GradedCompletion.component _ j y)), DiagramSpace.degreeProj_mem n _⟩)
    (fun x x' y => GradedCompletion.ext fun n => by
      simp only [GradedCompletion.component_mk, map_add, LinearMap.add_apply,
        Finset.sum_add_distrib])
    (fun r x y => GradedCompletion.ext fun n => by
      simp only [GradedCompletion.component_mk, map_smul, LinearMap.smul_apply,
        ← Finset.smul_sum])
    (fun x y y' => GradedCompletion.ext fun n => by
      simp only [GradedCompletion.component_mk, map_add, Finset.sum_add_distrib])
    (fun r x y => GradedCompletion.ext fun n => by
      simp only [GradedCompletion.component_mk, map_smul, ← Finset.smul_sum])

variable {k C C' S}

theorem component_pairing (x : JacobiSeries k (C ⊕ S)) (y : JacobiSeries k (C' ⊕ S)) (n : ℕ) :
    GradedCompletion.component _ n (pairing k C C' S x y) = DiagramSpace.degreeProj n
      (∑ i ∈ Finset.range (7 * n + 1), ∑ j ∈ Finset.range (7 * n + 1),
        DiagramSpace.pairing k C C' S (GradedCompletion.component _ i x)
          (GradedCompletion.component _ j y)) := by
  rw [pairing, LinearMap.mk₂_apply, GradedCompletion.component_mk]

end JacobiSeries

end FiniteTypeFoundations

end
