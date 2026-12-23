import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Bridge.Proofs.InfinityCat.Presheaves.FibrewiseOver
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaExistence
import Canon.Lemmas.InfinityCat.LeftAnodyneHomotopy
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.InfinityCat.TwistedArrow.Extension
import Canon.Lemmas.SSet.IsofibrationExamples

/-!
# Arrows out of the image of a functor

Let `j : C ⟶ D` be a functor of quasicategories, `q : E ⟶ Cᵒᵖ ⊗ D` a left fibration and `e` a map
from the twisted arrows of `C` to `E` over `Cᵒᵖ ⊗ D` that sends the identity of each `c` to an
initial vertex of `E` over `c`.  Then `E` is equivalent over `Cᵒᵖ ⊗ D` to the twisted arrows of `D`
with source in the image of `j`, compatibly with `e`.  For a Yoneda embedding and evaluation this
is the Yoneda lemma with its naturality.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.2; *Higher algebra*, Proposition 5.2.1.11.

## Main results

* `SSet.TwistedArrow.exists_isEquivalenceOver_of_isStronglyInitial`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

noncomputable section

namespace SSet.TwistedArrow

variable {C D E : SSet.{u}}

/-- A functor acts on twisted arrows over the sources in `C`. -/
lemma map_comp_twistedDiagonal (j : C ⟶ D) :
    edgewiseSubdivision.map j ≫ D.twistedDiagonal =
      (C.twistedDiagonal ≫ (C.op ◁ j)) ≫ (opFunctor.map j ▷ D) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc]
    exact (map_comp_source j).trans (Category.assoc _ _ _)
  · simp only [Category.assoc, whiskerRight_snd, whiskerLeft_snd]
    exact (map_comp_target j).trans (Category.assoc _ _ _)

/-- The twisted arrows out of an object are the fibre over it of those with source in the image. -/
lemma isStronglyInitial_fibre_of_fst [Quasicategory D] (j : C ⟶ D) (c : C.op _⦋0⦌)
    {v : (pullback (pullback.snd D.twistedDiagonal (opFunctor.map j ▷ D))
      (lift (SSet.const c) (𝟙 D))) _⦋0⦌}
    (hv : (pullback.fst (pullback.snd D.twistedDiagonal (opFunctor.map j ▷ D))
        (lift (SSet.const c) (𝟙 D)) ≫ pullback.fst _ _).app _ v =
      idArrow (j.app _ (opObjEquiv c))) :
    InfinityCat.IsStronglyInitial v := by
  have hc : lift (SSet.const c) (𝟙 D) ≫ (opFunctor.map j ▷ D) =
      lift (SSet.const ((opFunctor.map j).app _ c)) (𝟙 D) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, const_comp]
    · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
  have h₁ := (IsPullback.of_hasPullback
    (pullback.snd D.twistedDiagonal (opFunctor.map j ▷ D))
      (lift (SSet.const c) (𝟙 D))).paste_horiz
    (IsPullback.of_hasPullback D.twistedDiagonal (opFunctor.map j ▷ D))
  rw [hc] at h₁
  let c' : D.op _⦋0⦌ := (opFunctor.map j).app _ c
  let a : D ⟶ D.op ⊗ D := lift (SSet.const c') (𝟙 D)
  have ha : IsPullback a (stdSimplex.isTerminalObj₀.from D) (fst D.op D) (SSet.const c') :=
    IsPullback.mk' (by rw [lift_fst, SSet.comp_const])
      (fun Z φ φ' h _ ↦ by simpa [a] using congrArg (· ≫ snd _ _) h)
      fun Z b t h ↦ ⟨b ≫ snd _ _, CartesianMonoidalCategory.hom_ext _ _
        (by simp [a, h, SSet.comp_const]) (by simp [a]),
        stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact isStronglyInitial_of_isPullback_source (c := c') (t := stdSimplex.isTerminalObj₀.from _)
    (by simpa [stdSimplex.isTerminalObj₀.comp_from] using h₁.paste_vert ha) hv

/-- Let `e` be a map over `Cᵒᵖ ⊗ D` from the twisted arrows of `C` into a left fibration, sending
identities to initial vertices over their sources.  The twisted arrows of `D` with source in the
image of `j` are then equivalent over `Cᵒᵖ ⊗ D` to it, by a map that is `e` on arrows of `C`. -/
theorem exists_isEquivalenceOver_of_isStronglyInitial [Quasicategory C] [Quasicategory D]
    (j : C ⟶ D) {q : E ⟶ C.op ⊗ D} (hq : leftFibrations q)
    (e : edgewiseSubdivision.obj C ⟶ E) (he : e ≫ q = C.twistedDiagonal ≫ (C.op ◁ j))
    (hinit : ∀ (c : C.op _⦋0⦌) (v : (pullback q (lift (SSet.const c) (𝟙 D))) _⦋0⦌),
      (pullback.fst q (lift (SSet.const c) (𝟙 D))).app _ v =
        e.app _ (idArrow (opObjEquiv c)) → InfinityCat.IsStronglyInitial v) :
    ∃ φ : pullback D.twistedDiagonal (opFunctor.map j ▷ D) ⟶ E,
      InfinityCat.IsEquivalenceOver (pullback.snd D.twistedDiagonal (opFunctor.map j ▷ D)) q φ ∧
        InfinityCat.AreNaturallyEquivalentOver q
          (pullback.lift (edgewiseSubdivision.map j) (C.twistedDiagonal ≫ (C.op ◁ j))
            (map_comp_twistedDiagonal j) ≫ φ) e := by
  let R := pullback D.twistedDiagonal (opFunctor.map j ▷ D)
  let r : R ⟶ edgewiseSubdivision.obj D := pullback.fst _ _
  let p : R ⟶ C.op ⊗ D := pullback.snd _ _
  let g : edgewiseSubdivision.obj C ⟶ R :=
    pullback.lift (edgewiseSubdivision.map j) (C.twistedDiagonal ≫ (C.op ◁ j))
      (map_comp_twistedDiagonal j)
  have hrp : r ≫ D.twistedDiagonal = p ≫ (opFunctor.map j ▷ D) := pullback.condition
  have hgp : g ≫ p = C.twistedDiagonal ≫ (C.op ◁ j) := pullback.lift_snd _ _ _
  obtain ⟨φ, hφ, H, H₀, H₁, hH⟩ := exists_extension_along hq e he r (p ≫ fst _ _)
    (by rw [reassoc_of% hrp, whiskerRight_fst, Category.assoc]) g (pullback.lift_fst _ _ _)
    (by rw [reassoc_of% hgp, whiskerLeft_fst])
  have hp' : lift (p ≫ fst _ _) (r ≫ D.twistedDiagonal ≫ snd _ _) = p := by
    refine CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) ?_
    rw [lift_snd, reassoc_of% hrp, whiskerRight_snd]
  rw [hp'] at hφ
  have hp : leftFibrations p := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback _ _) (leftFibrations_twistedDiagonal D)
  have hFG : (g ≫ φ) ≫ q = e ≫ q := by rw [Category.assoc, hφ, hgp, he]
  refine ⟨φ, hp.isEquivalenceOver_of_fibrewise hq φ hφ fun b ↦ ?_,
    hq.areNaturallyEquivalentOver H H₀ H₁ (by rw [hH, hFG])⟩
  obtain ⟨H', H'₀, H'₁, hH'⟩ := hq.exists_reverse_over H H₀ H₁ hH
  -- the vertices over an object of `C`
  let c : C.op _⦋0⦌ := b.1
  let G : D ⟶ C.op ⊗ D := lift (SSet.const c) (𝟙 D)
  let k : (edgewiseSubdivision.obj C) _⦋0⦌ := idArrow (opObjEquiv c)
  let d : D _⦋0⦌ := j.app _ (opObjEquiv c)
  have hG : ∀ {Z : SSet.{u}}, (SSet.const d : Z ⟶ D) ≫ G =
      SSet.const ((c, d) : (C.op ⊗ D) _⦋0⦌) := fun {Z} => by
    refine (const_comp d G).trans (congrArg SSet.const ?_)
    exact Prod.ext (const_app_vertex c d) rfl
  have hek : ∀ {Z : SSet.{u}}, (SSet.const k : Z ⟶ _) ≫ e ≫ q = SSet.const d ≫ G := fun {Z} => by
    rw [he, hG, const_comp]
    refine congrArg SSet.const ?_
    exact congrArg (fun z : (C.op ⊗ C) _⦋0⦌ => (C.op ◁ j).app _ z)
      (twistedDiagonal_idArrow (opObjEquiv c))
  let X := pullback q G
  have hX : leftFibrations (pullback.snd q G) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _) hq
  have : Quasicategory X :=
    have := hX.innerFibration
    quasicategory_of_innerFibration (pullback.snd q G)
  let m : Δ[1] ⟶ X := pullback.lift (lift (SSet.const k) (𝟙 _) ≫ H') (SSet.const d) (by
    rw [Category.assoc, hH', lift_fst_assoc, hek])
  let u₀ : (Δ[0] : SSet.{u}) ⟶ X := pullback.lift (SSet.const k ≫ e) (SSet.const d)
    (by rw [Category.assoc, hek])
  let u₁ : (Δ[0] : SSet.{u}) ⟶ X := pullback.lift (SSet.const k ≫ g ≫ φ) (SSet.const d)
    (by rw [Category.assoc, hFG, hek])
  have hm₀ : stdSimplex.δ (1 : Fin 2) ≫ m = u₀ := by
    refine pullback.hom_ext ?_ ?_
    · simp only [m, u₀, Category.assoc, pullback.lift_fst]
      rw [← H'₀, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ H') ?_
      rw [stdSimplex.δ_one_eq_const]
      ext1 <;> simp [SSet.ι₀, comp_const]
    · simp only [m, u₀, Category.assoc, pullback.lift_snd, comp_const]
  have hm₁ : stdSimplex.δ (0 : Fin 2) ≫ m = u₁ := by
    refine pullback.hom_ext ?_ ?_
    · simp only [m, u₁, Category.assoc, pullback.lift_fst]
      rw [← H'₁, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ H') ?_
      rw [stdSimplex.δ_zero_eq_const]
      ext1 <;> simp [SSet.ι₁, comp_const]
    · simp only [m, u₁, Category.assoc, pullback.lift_snd, comp_const]
  have hm : X.IsInvertibleEdge (yonedaEquiv m) := hX.isInvertibleEdge_of_map (by
    rw [← yonedaEquiv_comp, pullback.lift_snd]
    rw [show yonedaEquiv (SSet.const d : Δ[1] ⟶ D) = D.σ 0 d from
      congrArg (fun f => D.map f d) (Quiver.Hom.unop_inj
        (SimplexCategory.isTerminalZero.hom_ext _ _))]
    exact isInvertibleEdge_degenerateEdge D d)
  obtain ⟨I⟩ := hm
  have hy : InfinityCat.IsStronglyInitial (yonedaEquiv u₁) := by
    have h₀ : InfinityCat.IsStronglyInitial (X.δ 1 (yonedaEquiv m)) := hinit c _ (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hm₀, ← yonedaEquiv_comp, pullback.lift_fst,
        yonedaEquiv_comp, yonedaEquiv_const])
    have := h₀.of_invStruct I
    rwa [← stdSimplex.yonedaEquiv_δ_comp, hm₁] at this
  let x₀ : (Δ[0] : SSet.{u}) ⟶ pullback p G := pullback.lift (SSet.const k ≫ g) (SSet.const d)
    (by rw [Category.assoc, hgp, ← he, hek])
  have hx : InfinityCat.IsStronglyInitial (yonedaEquiv x₀) :=
    isStronglyInitial_fibre_of_fst j c (by
      rw [← yonedaEquiv_comp]
      change yonedaEquiv (x₀ ≫ pullback.fst p G ≫ r) = _
      rw [pullback.lift_fst_assoc, Category.assoc, pullback.lift_fst, yonedaEquiv_comp,
        yonedaEquiv_const, map_idArrow])
  let φG : pullback p G ⟶ X := pullback.map p G q G φ (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans hφ.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hxy : φG.app _ (yonedaEquiv x₀) = yonedaEquiv u₁ := by
    rw [← yonedaEquiv_comp]
    refine congrArg yonedaEquiv (pullback.hom_ext ?_ ?_)
    · simp only [φG, x₀, u₁, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [φG, x₀, u₁, Category.assoc, pullback.lift_snd, Category.comp_id]
  have hb : (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C.op ⊗ D) =
      (SSet.const b.2 : (Δ[0] : SSet.{u}) ⟶ D) ≫ G := by
    rw [const_comp]
    exact congrArg SSet.const (Prod.ext (const_app_vertex c b.2).symm rfl)
  have key : ∀ s : (Δ[0] : SSet.{u}) ⟶ C.op ⊗ D, s = SSet.const b.2 ≫ G →
      HigherCat.IsWeakEquivalence (pullback.map p s q s φ (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hφ.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
    rintro _ rfl
    exact hp.isWeakEquivalence_fibre_of_isStronglyInitial hq φ hφ G hx (hxy ▸ hy) _
  exact key _ hb

end SSet.TwistedArrow
