import Canon.DerivedGeometry.SchemeStack
import Canon.Lemmas.DerivedGeometry.ClassicalStacks
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldPoints
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ZariskiGluing
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct

/-!
# Parts of a prestack determined by their points over discrete algebras

Let `P` be a set of points of a prestack, closed under maps, and `W` a derived stack.  We ask
whether maps to `W` from the points in `P` are determined by their values on those over discrete
algebras.  This is so if `P` has an initial point and its algebra is discrete, and it passes from
the union of a family of Zariski opens to every open that they cover.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, chapter 2, 2.6.

## Main definitions and results

* `DerivedGeometry.IsDeterminedByDiscretePoints p W P`.
* `DerivedGeometry.isLocalOver_preimage_discretePart`: maps along which derived stacks are local.
* `DerivedGeometry.isDeterminedByDiscretePoints_of_cover`: Zariski covers.
* `DerivedGeometry.isDeterminedByDiscretePoints_of_isStronglyInitial`: initial points.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat
open SSet hiding fullSubcomplex

noncomputable section

namespace DerivedGeometry

open animatedAlgebras LeftLocalization

variable {k : Type u} [CommRing k]

/-- **Change of prestack.**  Let derived stacks be local along a map `f` of prestacks.  If a derived
stack is local along the inclusion of the points of the source over discrete algebras, it is so for
the target. -/
theorem isLocalOver_preimage_discretePart [Algebra ℚ k] {F F' : SSet.{u + 1}} {f : F ⟶ F'}
    {w : F' ⟶ animatedAlgebras k} (hw : leftFibrations w) (hfw : leftFibrations (f ≫ w))
    (hf : ∀ V : Over (animatedAlgebras k), IsDerivedStack V → IsLocalOver V f w)
    {W : Over (animatedAlgebras k)} (hW : IsDerivedStack W)
    (h : IsLocalOver W ((discretePart k).preimage (f ≫ w)).ι (f ≫ w)) :
    IsLocalOver W ((discretePart k).preimage w).ι w := by
  have := quasicategory_discretePart k
  let A : (animatedAlgebras k).Subcomplex := discretePart k
  let G : Over (A : SSet.{u + 1}) := Over.mk (A.fromPreimage W.hom)
  have hB := LeftLocalization.isPullback_fromPreimage W.hom A
  have hG : leftFibrations G.hom :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hB hW.1
  -- maps to the discrete part of `W` do not see the points over other algebras
  have key : ∀ {Z : SSet.{u + 1}} {q : Z ⟶ animatedAlgebras k}, leftFibrations q →
      IsLocalOver G (A.preimage q).ι (q ≫ reflection k) := fun {Z q} hq =>
    isLocalAlong_of_restricts hG (restricts_preimage A (reflection k)
      (reflectionHomotopy k) lift_zero_reflectionHomotopy lift_one_reflectionHomotopy
      whiskerLeft_ι_reflectionHomotopy isInvertibleEdge_reflection_track q hq hG)
  let g : (A.preimage (f ≫ w) : SSet.{u + 1}) ⟶ (A.preimage w : SSet.{u + 1}) :=
    Subcomplex.lift ((A.preimage (f ≫ w)).ι ≫ f) (by rintro d _ ⟨x, rfl⟩; exact x.2)
  have hg : g ≫ (A.preimage w).ι = (A.preimage (f ≫ w)).ι ≫ f := Subcomplex.lift_ι _ _
  have hfG : IsLocalOver G f (w ≫ reflection k) :=
    (IsLocalOver.pullback_iff (V := G) (reflection k) f w).1 (hf _
      (isDerivedStack_pullback_discretePart
        (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hW))
  have hfwG := key hfw
  rw [Category.assoc] at hfwG
  have hgG : IsLocalOver G g ((A.preimage w).ι ≫ w ≫ reflection k) :=
    IsLocalOver.of_comp_right (key hw) (by rw [hg]; exact hfwG.comp hfG)
  rw [preimage_ι_comp_retraction A (reflection k) (reflectionHomotopy k)
    lift_one_reflectionHomotopy whiskerLeft_ι_reflectionHomotopy] at hgG
  have hgW : IsLocalOver W g ((A.preimage w).ι ≫ w) :=
    (Subcomplex.fromPreimage_ι A w).symm ▸ (IsLocalOver.iff_of_isPullback (V := W) (V' := G) hB g
      (A.fromPreimage w)).1 hgG
  exact IsLocalOver.of_comp_left hgW (by rw [hg]; exact h.comp (hf W hW))

variable {X : SSet.{u + 1}} {p : X ⟶ animatedAlgebras k} {W : Over (animatedAlgebras k)}

variable (p W) in
/-- Maps to `W` from the points in `P` are determined by their values on those over discrete
algebras. -/
def IsDeterminedByDiscretePoints (P : Set (X _⦋0⦌)) : Prop :=
  Restricts (subInclusion p (show fullSubcomplex X
    (p.app _ ⁻¹' (discretePart k).obj (op ⦋0⦌) ∩ P) ≤ fullSubcomplex X P from
      fun _ _ hx v => (hx v).2)) W

/-- The condition on the part `P`, in terms of the simplicial set of its points alone. -/
theorem isDeterminedByDiscretePoints_iff (hW : leftFibrations W.hom) (P : Set (X _⦋0⦌)) :
    IsDeterminedByDiscretePoints p W P ↔
      IsLocalOver W ((discretePart k).preimage ((fullSubcomplex X P).ι ≫ p)).ι
        ((fullSubcomplex X P).ι ≫ p) := by
  let w : (fullSubcomplex X P : SSet.{u + 1}) ⟶ animatedAlgebras k := (fullSubcomplex X P).ι ≫ p
  have e : (fullSubcomplex X (p.app _ ⁻¹' (discretePart k).obj (op ⦋0⦌) ∩ P)).preimage
      (fullSubcomplex X P).ι = (discretePart k).preimage w :=
    preimage_fullSubcomplex_eq _ _ fun z =>
      ⟨fun h => (vertex_mem_fullSubcomplex_iff _).1 h.1,
        fun h => ⟨(vertex_mem_fullSubcomplex_iff _).2 h, (vertex_mem_fullSubcomplex_iff _).1 z.2⟩⟩
  have i := preimageIso p (show fullSubcomplex X
    (p.app _ ⁻¹' (discretePart k).obj (op ⦋0⦌) ∩ P) ≤ fullSubcomplex X P from
      fun _ _ hx v => (hx v).2)
  rw [e] at i
  have hm : Mono (subι w ((discretePart k).preimage w)).left :=
    inferInstanceAs (Mono ((discretePart k).preimage w).ι)
  exact Iff.trans ⟨Restricts.of_arrowIso i.symm, Restricts.of_arrowIso i⟩
    (restricts_iff_isLocalAlong hW (subι w ((discretePart k).preimage w)))

/-- A strongly initial vertex is so in the preimage of a full subcomplex that contains it. -/
private theorem isStronglyInitial_preimage {Z B : SSet.{u + 1}} {w : Z ⟶ B} {P : Set (B _⦋0⦌)}
    {x : Z _⦋0⦌} (hx : IsStronglyInitial x)
    (hxA : x ∈ ((fullSubcomplex B P).preimage w).obj (op ⦋0⦌)) :
    IsStronglyInitial (X := ((fullSubcomplex B P).preimage w : SSet.{u + 1})) ⟨x, hxA⟩ := by
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := hx n (σ ≫ ((fullSubcomplex B P).preimage w).ι) (congrArg Subtype.val hσ)
  have hτ' : ∀ z : (Δ[n + 1] : SSet.{u + 1}) _⦋0⦌, w.app _ (τ.app _ z) ∈ P := fun z => by
    have hz : z ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u + 1}).Subcomplex).obj (op ⦋0⦌) := fun hs => by
      obtain ⟨a, ha⟩ := hs (⟨0, by omega⟩ : Fin (n + 2))
      obtain ⟨b, hb⟩ := hs (⟨1, by omega⟩ : Fin (n + 2))
      have hab : a = b := Subsingleton.elim (α := Fin 1) a b
      subst hab
      exact Nat.zero_ne_one (congrArg Fin.val (ha.symm.trans hb))
    have e : τ.app (op ⦋0⦌) z = (σ.app (op ⦋0⦌) ⟨z, hz⟩).1 :=
      congrArg (fun f : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Z => f.app (op ⦋0⦌) ⟨z, hz⟩) hτ
    rw [e]
    exact (vertex_mem_fullSubcomplex_iff _).1 (σ.app (op ⦋0⦌) ⟨z, hz⟩).2
  refine ⟨Subcomplex.lift τ (by
    rintro d _ ⟨z, rfl⟩
    exact fun v => Set.mem_of_eq_of_mem (NatTrans.naturality_apply (τ ≫ w) v.op z).symm
      (hτ' ((Δ[n + 1] : SSet.{u + 1}).map v.op z))), ?_⟩
  exact (cancel_mono ((fullSubcomplex B P).preimage w).ι).1
    ((Category.assoc _ _ _).trans ((whisker_eq _ (Subcomplex.lift_ι τ _)).trans hτ))

/-- Left fibrations are local along the inclusion of a strongly initial vertex. -/
private theorem isLocalOver_initialVertex {Z : SSet.{u + 1}} {w : Z ⟶ animatedAlgebras k}
    {x : Z _⦋0⦌} (hx : IsStronglyInitial x) (hW : leftFibrations W.hom) :
    IsLocalOver W (SSet.yonedaEquiv.symm x) w :=
  isLocalAlong_of_leftAnodyne _ hx.leftAnodyne hW

/-- A part with an initial point over an algebra without homotopy in positive degrees is determined
by its points over discrete algebras. -/
theorem isDeterminedByDiscretePoints_of_isStronglyInitial (hp : leftFibrations p)
    (hW : leftFibrations W.hom) {P : Set (X _⦋0⦌)}
    (hP : ∀ {a b : X _⦋0⦌}, Edge a b → a ∈ P → b ∈ P)
    {y : (fullSubcomplex X P : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (ht : IsTruncated 0 (p.app _ y.1)) : IsDeterminedByDiscretePoints p W P := by
  have := animatedAlgebras.quasicategory k
  let Y : Prestack k := ⟨Over.mk ((fullSubcomplex X P).ι ≫ p),
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (leftFibrations_fullSubcomplex_ι P hP) hp⟩
  obtain ⟨R, e, he⟩ := exists_edge_ofAlgebraFunctor_of_isTruncated ht
  obtain ⟨I⟩ := he.nonempty_invStruct
  obtain ⟨x, -, hx, hxR, -⟩ := Y.property.exists_isStronglyInitial_of_invertible hy rfl I.inv
    ⟨⟨e, I.invHomId, I.homInvId⟩⟩
  have hxA : x ∈ ((discretePart k).preimage ((fullSubcomplex X P).ι ≫ p)).obj (op ⦋0⦌) := by
    change Y.obj.hom.app _ x ∈ (discretePart k).obj (op ⦋0⦌)
    rw [hxR]
    exact (vertex_mem_fullSubcomplex_iff _).2 fun i => isConstantSpace_discreteKanComplex _
  let x' : ((discretePart k).preimage ((fullSubcomplex X P).ι ≫ p) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨x, hxA⟩
  have hx' : IsStronglyInitial x' := isStronglyInitial_preimage hx hxA
  have hι : SSet.yonedaEquiv.symm x' ≫
      ((discretePart k).preimage ((fullSubcomplex X P).ι ≫ p)).ι = SSet.yonedaEquiv.symm x := rfl
  exact (isDeterminedByDiscretePoints_iff hW P).2
    (IsLocalOver.of_comp_left (isLocalOver_initialVertex hx' hW)
      (by rw [hι]; exact isLocalOver_initialVertex hx hW))

/-- **Covers.**  If Zariski opens cover an open `Q` and their union is determined by its points over
discrete algebras, so is `Q`. -/
theorem isDeterminedByDiscretePoints_of_cover [Algebra ℚ k] (hp : leftFibrations p)
    (hW : IsDerivedStack W) {S : Set (Set (X _⦋0⦌))} (hS : ∀ P ∈ S, IsZariskiOpen (piZero k) p P)
    {Q : Set (X _⦋0⦌)} (hQ : IsZariskiOpen (piZero k) p Q) (hSQ : ⋃₀ S ⊆ Q)
    (hcov : ∀ x ∈ Q, IsField (pointRing (piZero k) p x) → x ∈ ⋃₀ S)
    (h : IsDeterminedByDiscretePoints p W (⋃₀ S)) : IsDeterminedByDiscretePoints p W Q := by
  have := animatedAlgebras.quasicategory k
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hlf : ∀ P : Set (X _⦋0⦌), (∀ {a b : X _⦋0⦌}, Edge a b → a ∈ P → b ∈ P) →
      leftFibrations ((fullSubcomplex X P).ι ≫ p) := fun P hP =>
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (leftFibrations_fullSubcomplex_ι P hP) hp
  have hQ' := hlf Q fun e => hQ.mem_of_edge e
  have hle : fullSubcomplex X (⋃₀ S) ≤ fullSubcomplex X Q := fun _ _ hx v => hSQ (hx v)
  rw [isDeterminedByDiscretePoints_iff hW.1] at h ⊢
  refine isLocalOver_preimage_discretePart (f := Subcomplex.homOfLE hle) hQ'
    (hlf _ fun e ⟨P, hP, ha⟩ => ⟨P, hP, (hS P hP).mem_of_edge e ha⟩) (fun V hV => ?_) hW h
  have h₁ := restricts_iUnion_of_isZariskiOpen (piZero k) hV.1
    (restricts_unitArrows_of_isDerivedStack hT hV) exists_edge_field hQ'
    (fun P : S => (fullSubcomplex X Q).ι.app _ ⁻¹' P.1) (fun P => (hS _ P.2).preimage _ _)
    fun x hx => by
      obtain ⟨P, hP, hxP⟩ := hcov _ ((vertex_mem_fullSubcomplex_iff _).1 x.2) hx
      exact ⟨⟨P, hP⟩, hxP⟩
  rw [← Set.preimage_iUnion, ← Set.sUnion_eq_iUnion] at h₁
  have hm : Mono (subInclusion p hle).left := inferInstanceAs (Mono (Subcomplex.homOfLE hle))
  exact (restricts_iff_isLocalAlong hV.1 (subInclusion p hle)).1
    (Restricts.of_arrowIso (preimageIso p hle) h₁)

end DerivedGeometry

end
