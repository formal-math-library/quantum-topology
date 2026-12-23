/-
The groups of loops and of loops of loops of Kan complexes, along maps.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.DoubleLoops
import Canon.FusionFieldTheory.Proofs.Boundary.LiftLoops
import Canon.FusionFieldTheory.Proofs.LaxCoslice.ComponentEquivalence
import Canon.FusionFieldTheory.Proofs.Powers.ColourSequence
import Mathlib.CategoryTheory.Conj

/-!
# The groups of loops along maps

The classes of loops at a point of a Kan complex form the automorphisms of the point in the
homotopy category, so a map sending a point to another gives a homomorphism of these groups, and
a component equivalence an isomorphism. Applied to spaces of loops this gives the same for loops
of loops. Two maps joined by a family of paths which is constant at the point give one
homomorphism of loops of loops.

## Main results

* `FusionFieldTheory.Colour.pathsAut`, `loopsAut`: the homomorphisms.
* `FusionFieldTheory.Colour.exists_loops_lift`: loops composing as a group lift along component
  equivalences.
* `FusionFieldTheory.Colour.loopsAut_ev_eq`: **maps joined by a based family of paths.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace FusionFieldTheory.Colour

variable {K K' K'' : SSet.{0}} [SSet.KanComplex K] [SSet.KanComplex K'] [SSet.KanComplex K'']

instance (x : K _⦋0⦌) : SSet.KanComplex (loopsAt x) :=
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  kanComplex_hoPullback _ _

/-- A point as an object of the homotopy category of its Kan complex. -/
abbrev pathPoint (s : K _⦋0⦌) : HoPoint (isSegalSpace_const (K := K)) := ⟨s⟩

/-- The homomorphism of classes of loops of a map. -/
def pathsAut (f : K ⟶ K') {s : K _⦋0⦌} {t : K' _⦋0⦌} (hf : f.app (op ⦋0⦌) s = t) :
    Aut (pathPoint s) →* Aut (pathPoint t) :=
  (eqToIso (congrArg HoPoint.mk hf)).conjAut.toMonoidHom.comp
    ((HoPoint.map (constSpaceMap f)).mapAut (pathPoint s))

/-- The arrow of the image of a class of loops is the image of its arrow. -/
theorem arrow_pathsAut (f : K ⟶ K') {s : K _⦋0⦌} {t : K' _⦋0⦌} (hf : f.app (op ⦋0⦌) s = t)
    (a : Aut (pathPoint s)) :
    HoPoint.arrow (pathsAut f hf a).hom = (HoPoint.arrow a.hom).map (constSpaceMap f) := by
  subst hf
  have h : ∀ {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z} {p : HoPoint hZ} (e : p = p)
      (u : Aut p), (eqToIso e).conjAut u = u := fun e u => Iso.ext (by simp [Iso.conjAut_hom,
        Iso.conj_apply])
  exact (congrArg (fun u : Aut _ => HoPoint.arrow u.hom) (h _ _)).trans (HoPoint.arrow_map _ _)

/-- The homomorphisms compose. -/
theorem pathsAut_comp (f : K ⟶ K') (g : K' ⟶ K'') {s : K _⦋0⦌} {t : K' _⦋0⦌} {u : K'' _⦋0⦌}
    (hf : f.app (op ⦋0⦌) s = t) (hg : g.app (op ⦋0⦌) t = u)
    (hfg : (f ≫ g).app (op ⦋0⦌) s = u) (a : Aut (pathPoint s)) :
    pathsAut (f ≫ g) hfg a = pathsAut g hg (pathsAut f hf a) :=
  Iso.ext (HoPoint.arrow_injective ((arrow_pathsAut _ _ a).trans
    (((congrArg (fun w => HoArrow.map w (HoPoint.arrow a.hom))
      (Functor.map_comp _ _ _)).trans (HoArrow.map_map _ _ _).symm).trans
        ((congrArg (HoArrow.map _) (arrow_pathsAut f hf a).symm).trans
          (arrow_pathsAut g hg _).symm))))

/-- A component equivalence identifies the classes of loops. -/
theorem bijective_pathsAut {f : K ⟶ K'} (hc : IsComponentEquivalence f) {s : K _⦋0⦌}
    {t : K' _⦋0⦌} (hf : f.app (op ⦋0⦌) s = t) : Function.Bijective (pathsAut f hf) := by
  obtain ⟨A, φ, i, hφ, hi, rfl⟩ := hc
  have hb := bijective_mapπ₀_map_of_componentInclusion hφ hi s s
  refine (eqToIso (congrArg HoPoint.mk hf)).conjAut.bijective.comp ⟨fun a b h => Iso.ext ?_,
    fun x => ?_⟩
  · exact hb.1 (congrArg Iso.hom h)
  · obtain ⟨d, hd⟩ := hb.2 x.hom
    have := HoPoint.isIso_constSpace (p := pathPoint s) (q := pathPoint s) d
    exact ⟨@asIso _ _ (pathPoint s) (pathPoint s) d this, Iso.ext hd⟩

/-- Loops composing as a group lift along a component equivalence up to classes. -/
theorem exists_loops_lift {f : K ⟶ K'} (hc : IsComponentEquivalence f) {s : K _⦋0⦌}
    {t : K' _⦋0⦌} (hf : f.app (op ⦋0⦌) s = t) {Γ : Type} [Group Γ] (l : Γ → (Δ[1] ⟶ K'))
    (hl : ∀ γ i, intervalVertex i ≫ l γ = SSet.const t)
    (hmul : ∀ γ δ, HoArrow.IsComposite (pathArrow (l γ)) (pathArrow (l δ))
      (pathArrow (l (γ * δ)))) :
    ∃ l' : Γ → (Δ[1] ⟶ K), (∀ γ i, intervalVertex i ≫ l' γ = SSet.const s) ∧
      (∀ γ, pathArrow (l' γ ≫ f) = pathArrow (l γ)) ∧
      ∀ γ δ, HoArrow.IsComposite (pathArrow (l' γ)) (pathArrow (l' δ))
        (pathArrow (l' (γ * δ))) := by
  choose a ha using fun γ ↦ HoPoint.exists_arrow_eq (pathArrow (l γ))
    (p := pathPoint t) (q := pathPoint t)
    ((congrArg SSet.yonedaEquiv (hl γ 0)).trans (SSet.yonedaEquiv_const _))
    ((congrArg SSet.yonedaEquiv (hl γ 1)).trans (SSet.yonedaEquiv_const _))
  have hiso : ∀ γ, IsIso (a γ) := fun γ ↦ HoPoint.isIso_constSpace _
  have hb := bijective_pathsAut hc hf
  choose b hb' using fun γ ↦ hb.2 (asIso (a γ))
  choose l' h₀ h₁ hl' using fun γ ↦ exists_pathArrow_eq (K := K) (HoPoint.arrow (b γ).hom)
  refine ⟨l', fun γ => Fin.forall_fin_two.2 ⟨h₀ γ, h₁ γ⟩, fun γ => ?_, fun γ δ => ?_⟩
  · rw [← pathArrow_map, hl', ← arrow_pathsAut f hf, hb']
    exact ha γ
  · rw [hl', hl', hl']
    refine (HoPoint.isComposite_arrow_iff _ _ _).2 ?_
    refine congrArg Iso.hom (hb.1 (a₁ := b δ * b γ) (a₂ := b (γ * δ)) ?_)
    rw [map_mul, hb', hb', hb']
    refine Iso.ext ((HoPoint.isComposite_arrow_iff (a γ) (a δ) _).1 ?_)
    rw [ha, ha, asIso_hom, ha]
    exact hmul γ δ

omit [SSet.KanComplex K] [SSet.KanComplex K'] [SSet.KanComplex K''] in
/-- Maps of spaces of loops compose. -/
theorem loopsMap_comp (f : K ⟶ K') (g : K' ⟶ K'') {s : K _⦋0⦌} {t : K' _⦋0⦌} {u : K'' _⦋0⦌}
    (hf : f.app (op ⦋0⦌) s = t) (hg : g.app (op ⦋0⦌) t = u)
    (hfg : (f ≫ g).app (op ⦋0⦌) s = u) :
    loopsMap f hf ≫ loopsMap g hg = loopsMap (f ≫ g) hfg :=
  (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullback.map_congr _ _ (Category.comp_id _) (Category.comp_id _) rfl)

/-- The homomorphism of classes of loops of loops of a map. -/
def loopsAut (f : K ⟶ K') {s : K _⦋0⦌} {t : K' _⦋0⦌} (hf : f.app (op ⦋0⦌) s = t) :
    Aut (pathPoint (constantLoop s)) →* Aut (pathPoint (constantLoop t)) :=
  pathsAut (loopsMap f hf) (Converse.loopsMap_constLoop f hf)

/-- The homomorphisms of loops of loops compose. -/
theorem loopsAut_comp (f : K ⟶ K') (g : K' ⟶ K'') {s : K _⦋0⦌} {t : K' _⦋0⦌} {u : K'' _⦋0⦌}
    (hf : f.app (op ⦋0⦌) s = t) (hg : g.app (op ⦋0⦌) t = u)
    (hfg : (f ≫ g).app (op ⦋0⦌) s = u) (a : Aut (pathPoint (constantLoop s))) :
    loopsAut (f ≫ g) hfg a = loopsAut g hg (loopsAut f hf a) := by
  unfold loopsAut
  refine Eq.trans ?_ (pathsAut_comp (loopsMap f hf) (loopsMap g hg) _ _
    ((congrArg (fun k => k.app (op ⦋0⦌) (constantLoop s)) (loopsMap_comp f g hf hg hfg)).trans
      (Converse.loopsMap_constLoop (f ≫ g) hfg)) a)
  congr 2
  exact (loopsMap_comp f g hf hg hfg).symm

/-- A component equivalence identifies the classes of loops of loops. -/
theorem bijective_loopsAut {f : K ⟶ K'} (hc : IsComponentEquivalence f) {s : K _⦋0⦌}
    {t : K' _⦋0⦌} (hf : f.app (op ⦋0⦌) s = t) : Function.Bijective (loopsAut f hf) := by
  obtain ⟨A, φ, i, hφ, hi, rfl⟩ := hc
  have := hi.kanComplex
  refine bijective_pathsAut ⟨_, loopsMap φ rfl, loopsMap i hf,
    Converse.isWeakEquivalence_loopsMap φ hφ rfl, ?_, loopsMap_comp φ i rfl hf hf⟩ _
  exact IsComponentInclusion.hoPullback_map (.of_isIso _) (.of_isIso _) hi _ _

/-- A constant map kills the loops of loops. -/
theorem loopsAut_const {s : K _⦋0⦌} (t : K' _⦋0⦌) (a : Aut (pathPoint (constantLoop s))) :
    loopsAut (SSet.const t : K ⟶ K') (const_app_vertex t s) a = 1 := by
  refine Iso.ext (HoPoint.arrow_injective ((arrow_pathsAut _ _ a).trans ?_))
  obtain ⟨P, -, -, hP⟩ := exists_pathArrow_eq (K := loopsAt s) (HoPoint.arrow a.hom)
  rw [← hP, pathArrow_map]
  refine Eq.trans ?_ ((pathArrow_const (constantLoop t)).trans (HoPoint.arrow_id _).symm)
  refine congrArg pathArrow (loops_hom_ext ?_)
  rw [uncurry_const_constantLoop, Category.assoc, loopsMap, hoPullback.map_path, ← Category.assoc,
    MonoidalClosed.uncurry_natural_right, SSet.comp_const]

/-- The evaluations of paths identify the loops of loops. -/
theorem bijective_loopsAut_ev (i : Fin 2) {p : (pathSpace K) _⦋0⦌} {t : K _⦋0⦌}
    (hp : (pathSpace.ev K i).app (op ⦋0⦌) p = t) :
    have := kanComplex_pathSpace K
    Function.Bijective (loopsAut (pathSpace.ev K i) hp) := by
  have := kanComplex_pathSpace K
  exact bijective_loopsAut ⟨_, _, 𝟙 K, isWeakEquivalence_pathSpace_ev K i,
    .of_isIso _, Category.comp_id _⟩ hp

/-- **Maps joined by a family of paths which is constant at the point give one map of loops of
loops.** -/
theorem loopsAut_ev_eq (π : K ⟶ pathSpace K') {s : K _⦋0⦌} {t : K' _⦋0⦌}
    (hπ : π.app (op ⦋0⦌) s = (pathSpace.const K').app (op ⦋0⦌) t) (i j : Fin 2)
    (hi : (π ≫ pathSpace.ev K' i).app (op ⦋0⦌) s = t)
    (hj : (π ≫ pathSpace.ev K' j).app (op ⦋0⦌) s = t) (a : Aut (pathPoint (constantLoop s))) :
    loopsAut (π ≫ pathSpace.ev K' i) hi a = loopsAut (π ≫ pathSpace.ev K' j) hj a := by
  have := kanComplex_pathSpace K'
  have he : ∀ k, (pathSpace.ev K' k).app (op ⦋0⦌) ((pathSpace.const K').app (op ⦋0⦌) t) = t :=
    fun k => congrArg (fun f => f.app (op ⦋0⦌) t) (pathSpace.const_ev K' k)
  rw [loopsAut_comp π _ hπ (he i) hi, loopsAut_comp π _ hπ (he j) hj]
  obtain ⟨b, hb⟩ := (bijective_loopsAut (f := pathSpace.const K') ⟨_, _, 𝟙 _,
    isWeakEquivalence_pathSpace_const K', .of_isIso _, Category.comp_id _⟩
    (s := t) rfl).2 (loopsAut π hπ a)
  have h : ∀ k, loopsAut (pathSpace.ev K' k) (he k) (loopsAut π hπ a) = b := fun k => by
    rw [← hb]
    refine (loopsAut_comp (pathSpace.const K') (pathSpace.ev K' k) rfl (he k) (he k) b).symm.trans
      ?_
    refine Iso.ext (HoPoint.arrow_injective ((arrow_pathsAut _ _ b).trans ?_))
    refine Eq.trans ?_ (HoPoint.map_id_arrow_eq (Z := constSimplicialSpace _) _)
    refine congrArg (HoArrow.map · _)
      ((congrArg constSpaceMap ?_).trans (CategoryTheory.Functor.map_id _ _))
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [loopsMap]
    · simp [loopsMap]
    · simp [loopsMap, pathSpace.const_ev]
  rw [h i, h j]

end FusionFieldTheory.Colour
