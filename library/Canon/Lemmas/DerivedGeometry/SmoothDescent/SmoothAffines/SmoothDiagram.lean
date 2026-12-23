import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasTuples
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.SemisimplicialShift
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.SplitTuples
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothPointCoproduct
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy
import Canon.Lemmas.InfinityCat.PullbackCoproductInitial
import Canon.Lemmas.InfinityCat.MarkedDescent.NerveValues

/-!
# The diagram of the tuples of a smooth atlas

An injective map of positions carries the initial tuple of its source to the restriction of that of
its target.  The latter is the coproduct of the former with the initial tuple of the other
positions, so the map of affines is smooth.  So the initial tuples over the semisimplex category
form a diagram of smooth dg points with smooth maps.

## Main results

* `DerivedGeometry.Prestack.isSmooth_tupleEdge`: the maps are smooth.
* `DerivedGeometry.Prestack.range_tupleDiagram_le`: the diagram lies in the smooth points.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MappingFamily (family toBase)
open SSet (edgeClass)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k} {ι : Type (u + 1)} (v : ι → Y.points _⦋0⦌)

/-- The tuples of the atlas over the dg points, over the semisimplex category. -/
abbrev semiAtlasTuples : (LabelledIndex semiSimplices.{u + 1} ι)ᵒᵖ ⥤ SSet.{u + 1} :=
  labelledTuples semiSimplices (toBase (sliceUnion.proj v) (dgPoints.point Y))
    (familyLabel (atlasLabel v) (sliceUnion.proj v) (dgPoints.point Y)) (fun _ _ => rfl)

/-- The images of the tuples of the atlas over the dg points. -/
abbrev semiAtlasImage :
    semiAtlasTuples v ⟶ (Functor.const _).obj (dgPoints Y : SSet.{u + 1}) :=
  labelledTuplesImage semiSimplices (toBase (sliceUnion.proj v) (dgPoints.point Y))
    (familyLabel (atlasLabel v) (sliceUnion.proj v) (dgPoints.point Y)) (fun _ _ => rfl)

variable {v} [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hv : ∀ i, IsSmoothPoint Y (v i))

include hT hv

/-- Every initial tuple lies over a smooth point. -/
theorem isSmoothPoint_tuple {j : LabelledIndex semiSimplices.{u + 1} ι}
    {x : ((semiAtlasTuples v).obj (op j)) _⦋0⦌} (hx : IsStronglyInitial x) :
    IsSmoothPoint Y ((dgPoints.point Y).app _ (((semiAtlasImage v).app (op j)).app _ x)) := by
  have := animatedAlgebras.quasicategory k
  have := (Y.2 : SSet.leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  obtain ⟨-, x₀, hx₀, hs⟩ := exists_atlasTuple_dgPoints hT hv semiSimplices.{u + 1} j
  exact isSmoothPoint_of_isStronglyInitial
    (p := (semiAtlasImage v).app (op j) ≫ dgPoints.point Y) hx₀ hx hs

/-- **The map to the restriction of a longer tuple is smooth.** -/
theorem isSmooth_tupleEdge {j l : LabelledIndex semiSimplices.{u + 1} ι} (g : j ⟶ l)
    (F : ((semiAtlasTuples v).obj (op j)) _⦋1⦌)
    (hF : IsStronglyInitial (((semiAtlasTuples v).obj (op j)).δ 1 F))
    (y : ((semiAtlasTuples v).obj (op l)) _⦋0⦌) (hy : IsStronglyInitial y)
    (hFy : ((semiAtlasTuples v).obj (op j)).δ 0 F = ((semiAtlasTuples v).map g.op).app _ y) :
    animatedAlgebras.IsSmooth ((dgPoints.point Y ≫ Y.proj).app _
      (((semiAtlasImage v).app (op j)).app _ F)) := by
  have := quasicategory_dgPoints Y
  have := animatedAlgebras.quasicategory k
  let rj : (semiAtlasTuples v).obj (op j) ⟶ (dgPoints Y : SSet.{u + 1}) :=
    (semiAtlasImage v).app (op j)
  have hrj : leftFibrations rj := (exists_atlasTuple_dgPoints hT hv semiSimplices.{u + 1} j).1
  have := hrj.innerFibration
  have : Quasicategory ((semiAtlasTuples v).obj (op j)) := quasicategory_of_innerFibration rj
  let pos := (semiSimplices.map g.1).toOrderHom
  have hpos : StrictMono pos := strictMono_semiSimplices_map g.1
  let A : Finset (Fin ((semiSimplices.obj l.obj).len + 1)) := (Finset.univ.image pos)ᶜ
  have hA : ∀ a, a ∈ A ↔ ∀ b, pos b ≠ a := fun a => by simp [A]
  let e : Edge (((semiAtlasTuples v).obj (op j)).δ 1 F)
      (((semiAtlasTuples v).map g.op).app _ y) := Edge.mk F rfl hFy
  by_cases hAe : A = ∅
  · have hbij : Function.Bijective pos := ⟨hpos.injective, fun a => by
      by_contra h
      have : a ∈ A := (hA a).2 fun b hb => h ⟨b, hb⟩
      rw [hAe] at this
      exact absurd this (Finset.notMem_empty a)⟩
    have := isIso_labelledTuples_map (e := semiSimplices.{u + 1})
      (c := familyLabel (atlasLabel v) (sliceUnion.proj v) (dgPoints.point Y)) (fun _ _ => rfl)
      (toBase (sliceUnion.proj v) (dgPoints.point Y)) g hbij
    have hty := (isStronglyInitial_app_iff_of_isIso ((semiAtlasTuples v).map g.op) y).2 hy
    exact animatedAlgebras.isSmooth_of_isInvertibleEdge (e.map (rj ≫ dgPoints.point Y ≫ Y.proj))
      ((hF.isInvertibleEdge hty e).map _)
  · obtain ⟨m, hm⟩ : ∃ m, A.card = m + 1 := Nat.exists_eq_succ_of_ne_zero
      (fun h => hAe (Finset.card_eq_zero.1 h))
    let i : AsSmall.{u + 1} SemiSimplexCategory := AsSmall.up.obj ⟨m⟩
    let emb := A.orderEmbOfFin hm
    let hh := semiHom (i := i) (j := l.obj) emb emb.strictMono
    have hhe : ∀ b, (semiSimplices.map hh).toOrderHom b = emb b := semiHom_apply _ _
    let k' : LabelledIndex semiSimplices.{u + 1} ι := ⟨i, fun b => l.label (emb b)⟩
    let h : k' ⟶ l := ⟨hh, fun b => congrArg l.label (hhe b)⟩
    have hbij : Function.Bijective (Sum.elim pos (semiSimplices.map h.1).toOrderHom) := by
      refine ⟨Function.Injective.sumElim hpos.injective (fun a b hab => emb.injective
        ((hhe a).symm.trans (hab.trans (hhe b)))) fun a b hab => ?_, fun a => ?_⟩
      · exact (hA _).1 (A.orderEmbOfFin_mem hm b) a (hab.trans (hhe b))
      · by_cases ha : a ∈ A
        · obtain ⟨b, hb⟩ : a ∈ Set.range emb := by
            rw [A.range_orderEmbOfFin hm]
            exact ha
          exact ⟨Sum.inr b, (hhe b).trans hb⟩
        · rw [hA] at ha
          push Not at ha
          obtain ⟨b, hb⟩ := ha
          exact ⟨Sum.inl b, hb⟩
    obtain ⟨hrk₀, z, hz, -⟩ := exists_atlasTuple_dgPoints hT hv semiSimplices.{u + 1} k'
    let rk : (semiAtlasTuples v).obj (op k') ⟶ (dgPoints Y : SSet.{u + 1}) :=
      (semiAtlasImage v).app (op k')
    have hrk : leftFibrations rk := hrk₀
    have := hrk.innerFibration
    have : Quasicategory ((semiAtlasTuples v).obj (op k')) := quasicategory_of_innerFibration rk
    obtain ⟨M, hM, hMs, -⟩ := exists_isIso_labelledPart_split (e := semiSimplices.{u + 1})
      (c := familyLabel (atlasLabel v) (sliceUnion.proj v) (dgPoints.point Y)) (fun _ _ => rfl)
      (toBase (sliceUnion.proj v) (dgPoints.point Y)) g h hbij
    have := hM
    let w := M.app _ y
    have hw : IsStronglyInitial w := (isStronglyInitial_app_iff_of_isIso M y).2 hy
    obtain ⟨e₁⟩ := hz.nonempty_edge ((Limits.pullback.fst rk rj).app _ w)
    let e₂ : Edge (((semiAtlasTuples v).obj (op j)).δ 1 F) ((Limits.pullback.snd rk rj).app _ w) :=
      e.ofEq rfl (ConcreteCategory.congr_hom (NatTrans.congr_app hMs (op ⦋0⦌)) y).symm
    let b := (e₂.map rj).ofEq rfl (snd_app_pullback w)
    have hcop := existsUnique_of_isStronglyInitial_pullback hrk hrj hz hF hw (edgeClass e₁)
      (edgeClass e₂)
    refine (isSmoothPoint_coproduct hT (isSmoothPoint_tuple hT hv hz) (isSmoothPoint_tuple hT hv hF)
      (e₁.map rk) b fun z' p₁ p₂ => ?_).2
    exact (existsUnique_congr fun t => and_congr Iff.rfl (iff_of_eq (congrArg (fun c => c ≫ t = p₂)
      (edgeClass_ofEq_tgt (e₂.map rj) (snd_app_pullback w))))).2 (hcop z' p₁ p₂)

/-- **The diagram of the initial tuples lies in the smooth points.** -/
theorem range_tupleDiagram_le
    {φ : nerve (LabelledIndex semiSimplices.{u + 1} ι) ⟶
      relativeContravariantNerve (semiAtlasTuples v)}
    (hφ : ∀ i, ∃ x, IsStronglyInitial x ∧ φ.app (op ⦋0⦌) (nerveEquiv.symm i) =
      (relativeContravariantNerve.inclusion (semiAtlasTuples v) i).app _ x) :
    Subcomplex.range (φ ≫ relativeContravariantNerve.desc (semiAtlasImage v)) ≤ smoothPoints Y := by
  have hvert : ∀ a : (nerve (LabelledIndex semiSimplices.{u + 1} ι)) _⦋0⦌,
      ∃ i x, IsStronglyInitial x ∧
        φ.app _ a = (relativeContravariantNerve.inclusion (semiAtlasTuples v) i).app _ x := fun a => by
    obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective a
    exact ⟨i, hφ i⟩
  refine range_le_edgeSubcomplex _ _ fun w => ?_
  have hend : ∀ a, IsSmoothPoint Y ((dgPoints.point Y).app _
      ((φ ≫ relativeContravariantNerve.desc (semiAtlasImage v)).app (op ⦋0⦌) a)) := fun a => by
    obtain ⟨i, x, hx, ha⟩ := hvert a
    refine Eq.mpr (congrArg (fun z => IsSmoothPoint Y ((dgPoints.point Y).app _ z)) ?_)
      (isSmoothPoint_tuple hT hv hx)
    exact (congrArg ((relativeContravariantNerve.desc (semiAtlasImage v)).app _) ha).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (relativeContravariantNerve.inclusion_desc (semiAtlasImage v) i) _) x)
  refine ⟨?_, ?_, ?_⟩
  · rw [← δ_naturality_apply]
    exact hend _
  · rw [← δ_naturality_apply]
    exact hend _
  let σ : ContravariantNerveSimplex (semiAtlasTuples v) ⦋1⦌ := φ.app _ w
  have hfam : ∀ θ : ⦋0⦌ ⟶ ⦋1⦌, IsStronglyInitial (σ.family ⦋0⦌ θ) := fun θ => by
    obtain ⟨i, x, hx, ha⟩ := hvert ((nerve (LabelledIndex semiSimplices.{u + 1} ι)).map θ.op w)
    let t : ContravariantNerveSimplex (semiAtlasTuples v) ⦋0⦌ :=
      (relativeContravariantNerve (semiAtlasTuples v)).map θ.op σ
    rw [relativeContravariantNerve.family_eq_firstValue σ θ t rfl rfl]
    exact relativeContravariantNerve.isStronglyInitial_firstValue_inclusion i hx t
      ((NatTrans.naturality_apply φ θ.op w).symm.trans ha) rfl
  have hcomp : ∀ a : Fin 2, ((semiAtlasTuples v).map (σ.chain.map
      (homOfLE (Fin.zero_le ((SimplexCategory.δ a).toOrderHom 0)))).op).app _
        (σ.family ⦋0⦌ (SimplexCategory.δ a)) =
      ((semiAtlasTuples v).obj (op (σ.chain.obj 0))).δ a (σ.family ⦋1⦌ (𝟙 _)) :=
    fun a => relativeContravariantNerve.compat_id σ (SimplexCategory.δ a)
  refine isSmooth_tupleEdge hT hv (σ.chain.map (homOfLE (Fin.zero_le _))) (σ.family ⦋1⦌ (𝟙 _)) ?_
    (σ.family ⦋0⦌ (SimplexCategory.δ 0)) (hfam _) (hcomp 0).symm
  rw [← hcomp 1]
  exact Eq.mpr (congrArg IsStronglyInitial (eq_of_heq
    (relativeContravariantNerve.map_transition_zero_heq σ.chain rfl _))) (hfam _)

end DerivedGeometry.Prestack

end
