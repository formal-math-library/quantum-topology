import Canon.DerivedGeometry.Atlas
import Canon.DerivedGeometry.Etale
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.Gluing
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.IdentityPoint

/-!
# The diagonal of an affine is a closed immersion

If animated `k`-algebras have pushouts and an initial object, then for an affine left fibration
`p : W ⟶ animatedAlgebras k` the base changes of the diagonal to affines are affine and surjective
on `π₀`: `π₀` takes them to pushouts of the multiplication map, which has a right inverse.

## Main results

* `DerivedGeometry.surjective_components_diagonal`: base changes of the diagonal, under a left
  adjoint to algebras.
* `DerivedGeometry.isAffineMorphismWith_diagonal`: the diagonal of an affine.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
open InfinityCat.NerveEdge DerivedGeometry.animatedAlgebras

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- In a pushout of algebras the map opposite a surjection is surjective. -/
theorem surjective_inl_of_isPushout {C R A P : CommAlgCat.{u} k} {f : C ⟶ R} {g : C ⟶ A}
    {i : R ⟶ P} {j : A ⟶ P} (h : IsPushout f g i j) (hg : Function.Surjective g.hom) :
    Function.Surjective i.hom := by
  have hj : ∀ a, j.hom a ∈ i.hom.range := fun a => by
    obtain ⟨x, rfl⟩ := hg a
    exact ⟨f.hom x, congrArg (fun φ : C ⟶ P => φ.hom x) h.w⟩
  let d : P ⟶ CommAlgCat.of k i.hom.range := h.desc (CommAlgCat.ofHom i.hom.rangeRestrict)
    (CommAlgCat.ofHom (j.hom.codRestrict _ hj)) (CommAlgCat.hom_ext (AlgHom.ext fun x =>
      Subtype.ext (congrArg (fun φ : C ⟶ P => φ.hom x) h.w)))
  have hd : d ≫ CommAlgCat.ofHom i.hom.range.val = 𝟙 P := h.hom_ext
    (by rw [h.inl_desc_assoc, Category.comp_id]; rfl)
    (by rw [h.inr_desc_assoc, Category.comp_id]; rfl)
  intro x
  obtain ⟨r, hr⟩ := (d.hom x).2
  exact ⟨r, hr.trans (congrArg (fun φ : P ⟶ P => φ.hom x) hd)⟩

/-- A surjective map of an edge of algebras is surjective between the ends of its chain. -/
theorem surjective_of_hom {x y : (nerve (CommAlgCat.{u} k)) _⦋0⦌} (e : SSet.Edge x y)
    (h : Function.Surjective (hom e).hom) : Function.Surjective
      ((show ComposableArrows (CommAlgCat.{u} k) 1 from e.edge).map
        (homOfLE (Fin.zero_le (1 : Fin 2)))).hom := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  have h' : hom (nerve.edgeMk f) = f := nerve.homEquiv_edgeMk f
  exact fun b => (h b).imp fun a ha => (congrArg (fun φ => (CommAlgCat.Hom.hom φ) a) h').symm.trans ha

/-- An isomorphism before a surjection does not spoil it. -/
theorem surjective_of_eq_comp {A B C : CommAlgCat.{u} k} {φ : A ⟶ C} {i : A ⟶ B} [IsIso i]
    {ψ : B ⟶ C} (h : φ = i ≫ ψ) (hψ : Function.Surjective ψ.hom) :
    Function.Surjective φ.hom := by
  subst h
  exact hψ.comp (ConcreteCategory.bijective_of_isIso i).2

/-- An edge from a vertex to the image of an initial vertex under a section has a surjective
map: it has a right inverse. -/
theorem surjective_hom_map {W P A : SSet.{u + 1}} {r : P ⟶ W} {p : W ⟶ A}
    {F : A ⟶ nerve (CommAlgCat.{u} k)} {w : W _⦋0⦌} (hw : IsStronglyInitial w) {z d : P _⦋0⦌}
    (hd : r.app _ d = w) (l : SSet.Edge z d) :
    Function.Surjective (hom ((l.map (r ≫ p)).map F)).hom := by
  subst hd
  obtain ⟨a⟩ := hw.nonempty_edge (r.app _ z)
  have h := (hw.hom_map_comp (p ≫ F) a (l.map r) (SSet.Edge.id _)).trans
    ((congrArg hom (SSet.Edge.map_id (f := p ≫ F) (x₀ := r.app _ d))).trans (hom_id _))
  intro x
  exact ⟨(hom (a.map (p ≫ F))).hom x, congrArg (fun φ => (CommAlgCat.Hom.hom φ) x) h⟩

/-- Composites of maps give one map to an edge. -/
theorem surjective_hom_map_map {S P A : SSet.{u + 1}} {τ : S ⟶ P} {q : P ⟶ A}
    {F : A ⟶ nerve (CommAlgCat.{u} k)} {x y : S _⦋0⦌} (m : SSet.Edge x y)
    (h : Function.Surjective (hom ((m.map (τ ≫ q)).map F)).hom) :
    Function.Surjective (hom ((m.map τ).map (q ≫ F))).hom :=
  h

/-- A left adjoint takes the base change of the diagonal of an affine to a surjection: it takes
that base change to a pushout of the diagonal, which has a right inverse. -/
theorem surjective_components_diagonal {A : SSet.{u + 1}} {hA : SSet.Quasicategory A}
    {hN : SSet.Quasicategory (nerve (CommAlgCat.{u} k) : SSet.{u + 1})}
    {F : A ⟶ nerve (CommAlgCat.{u} k)} {G : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ A}
    (adj : InfinityCat.Adjunction (C := ⟨A, hA⟩) (D := ⟨nerve (CommAlgCat.{u} k), hN⟩)
      (InducedCategory.homMk F) (InducedCategory.homMk G))
    {W : SSet.{u + 1}} {p : W ⟶ A} (hp : leftFibrations p)
    (hPP : leftFibrations ((fibreProduct p p).ι ≫ fst _ _ ≫ p)) {w : W _⦋0⦌}
    (hw : IsStronglyInitial w) {z : (fibreProduct p p : SSet.{u + 1}) _⦋0⦌}
    (hz : IsStronglyInitial z) {y : (fibreProduct p p : SSet.{u + 1}) _⦋0⦌}
    {c : (pointFibreProduct (diagonal p) y : SSet.{u + 1}) _⦋0⦌} (hc : IsStronglyInitial c) :
    Function.Surjective ((show ComposableArrows (CommAlgCat.{u} k) 1 from
      F.app _ (((fibreProduct p p).ι ≫ fst _ _ ≫ p).app _ (pointFibreProduct.edge c))).map
        (homOfLE (Fin.zero_le (1 : Fin 2)))).hom := by
  have := quasicategory_of_leftFibrations hPP
  let pr : (fibreProduct p p : SSet.{u + 1}) ⟶ W := (fibreProduct p p).ι ≫ fst _ _
  have hdp : diagonal p ≫ (fibreProduct p p).ι ≫ fst _ _ ≫ p = p := rfl
  let q := (fibreProduct p p).ι ≫ fst _ _ ≫ p
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ (fibreProduct p p : SSet.{u + 1}))
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have sq := (isPullback_fibreProduct (diagonal p) τ).flip
  have h₁ := HomInitial.isStronglyInitial_identity y
  obtain ⟨l₁⟩ := hz.nonempty_edge (τ.app _ (identityPoint y))
  obtain ⟨l₂⟩ := hz.nonempty_edge ((diagonal p).app _ w)
  obtain ⟨m₁⟩ := h₁.nonempty_edge (((pointFibreProduct (diagonal p) y).ι ≫ snd _ _).app _ c)
  obtain ⟨m₂⟩ := hw.nonempty_edge (((pointFibreProduct (diagonal p) y).ι ≫ fst _ _).app _ c)
  have hq₀ : leftFibrations (((pointFibreProduct (diagonal p) y).ι ≫ snd _ _) ≫ τ ≫ q) := by
    have hfst := MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) sq hτ
    exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) sq.w)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hdp))).symm ▸
      MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hfst hp
  have key := adj.isPushout_of_isPullback sq q hτ hPP (by rwa [hdp]) hq₀ hc h₁ hw hz l₁ l₂ m₁ m₂
  have hl₂ : Function.Surjective (hom ((l₂.map q).map F)).hom :=
    surjective_hom_map (r := pr) (p := p) (F := F) hw rfl l₂
  have hm := surjective_inl_of_isPushout key hl₂
  have hs := slicePointEdge_hom (q ≫ F) m₁
  have hsurj : Function.Surjective (hom ((slicePointEdge c.1.2).map (q ≫ F))).hom :=
    surjective_of_eq_comp hs (surjective_hom_map_map (τ := τ) (q := q) (F := F) m₁ hm)
  exact surjective_of_hom ((slicePointEdge c.1.2).map (q ≫ F)) hsurj


/-- Where animated algebras have pushouts and an initial one, the diagonal of an affine is affine
and surjective on components. -/
theorem isAffineMorphismWith_diagonal
    (hpush : HasColimitsOfShape (Limits.pushout intervalZero.{u + 1} intervalZero.{u + 1})
      (animatedAlgebras k))
    (hinit : ∃ g : (animatedAlgebras k) _⦋0⦌, IsStronglyInitial g)
    {W : SSet.{u + 1}} {p : W ⟶ animatedAlgebras k}
    (hp : leftFibrations p) {w : W _⦋0⦌} (hw : IsStronglyInitial w) :
    IsAffineMorphismWith ((fibreProduct p p).ι ≫ fst _ _ ≫ p)
      {e | Function.Surjective (piZeroMap e)} (diagonal p) := by
  have := animatedAlgebras.quasicategory k
  have hPP : leftFibrations ((fibreProduct p p).ι ≫ fst _ _ ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp ((fibreProduct p p).ι ≫ fst _ _) p
      (MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp)
        (isPullback_fibreProduct p p).flip hp) hp
  have := quasicategory_of_leftFibrations hPP
  have hpa : IsAffineMorphism p := isAffineMorphism_of_isStronglyInitial hpush p (q := 𝟙 _)
    (MorphismProperty.rlp_of_isIso _ _) (by rwa [Category.comp_id]) ⟨w, hw⟩
    hinit
  obtain ⟨z, hz⟩ := (exists_isStronglyInitial_iff_of_iso
    (isPullback_fibreProduct p p).isoPullback).2 (hpa.exists_isStronglyInitial_pullback hp hw)
  have hdp : diagonal p ≫ (fibreProduct p p).ι ≫ fst _ _ ≫ p = p := rfl
  refine ⟨animatedAlgebras.quasicategory k, hPP, by rwa [hdp], fun y => ?_⟩
  obtain ⟨c, hc⟩ := isAffineMorphism_of_isStronglyInitial hpush (diagonal p) hPP
    (by rwa [hdp]) ⟨w, hw⟩ ⟨z, hz⟩ y
  obtain ⟨hA, hN, ⟨adj⟩⟩ := exists_adjunction_piZero (k := k)
  exact ⟨c, hc, surjective_components_diagonal adj hp hPP hw hz hc⟩

end DerivedGeometry

end
