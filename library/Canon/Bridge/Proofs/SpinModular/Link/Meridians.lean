import Canon.Bridge.Proofs.SpinModular.FrameClasses.Exterior
import Canon.Bridge.Proofs.SpinModular.Link.Apart
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SelectComponents
import Canon.Other.Proofs.Lemmas.Knot.MoveFramed
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Diagram
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MovedExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.CoreLoops

/-!
# Meridian loops in general position

The components of a surgery link have framed meridian loops whose images in the surgery miss
finitely many given closed curves.

## Main results

* `Canon.SpinModular.exists_meridians_avoiding`
-/

noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace Canon.SpinModular

open SpatialFramedLink

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The components of a link followed by their meridians in a family of tubes. -/
def withMeridians {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3}
    (h : F.toLink.IsOpenTubeFamily τ) : Link where
  numComponents := F.numComponents + F.numComponents
  curve := Fin.append F.curve fun j t => τ j (0, unitPoint t)
  smooth i := by
    induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    exacts [F.smooth _, (h.smooth _).comp (contDiff_const.prodMk contDiff_unitPoint)]
  periodic i t := by
    induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    exacts [F.periodic _ t, by rw [unitPoint_periodic t]]
  deriv_ne_zero i t := by
    induction i using Fin.addCases with
    | left j => simpa using F.deriv_ne_zero j t
    | right j =>
      simp only [Fin.append_right]
      have hd := ((h.smooth j).differentiable (by simp)
        (0, unitPoint t)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_unitPoint t))
      rw [show (fun s => τ j (0, unitPoint s)) = τ j ∘ fun s => ((0 : ℝ), unitPoint s) from rfl,
        hd.deriv, ← map_zero (fderiv ℝ (τ j) (0, unitPoint t))]
      intro he
      have he' := congrArg Prod.snd ((h.deriv_bijective j _).1 he)
      simp [unitPoint_ne_zero, Complex.I_ne_zero, Real.pi_ne_zero] at he'
  eq_imp i j s t := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro e
    · exact ⟨congrArg _ (F.eq_imp _ _ s t e).1, (F.eq_imp _ _ s t e).2⟩
    · rw [← h.core] at e
      exact absurd (h.eq_imp _ _ _ _ e).2.1.symm (unitPoint_ne_zero t)
    · rw [← h.core] at e
      exact absurd (h.eq_imp _ _ _ _ e).2.1 (unitPoint_ne_zero s)
    · obtain ⟨hij, hz, -⟩ := h.eq_imp _ _ _ _ e
      exact ⟨congrArg _ hij, Canon.FlowHandle.exists_int_of_unitPoint_eq hz⟩

/-- The first components are those of the link. -/
theorem withMeridians_curve_left {F : SpatialFramedLink}
    {τ : Fin F.numComponents → ℝ × ℂ → E3} (h : F.toLink.IsOpenTubeFamily τ)
    (i : Fin F.numComponents) :
    (withMeridians h).curve (Fin.castAdd F.numComponents i) = F.curve i :=
  Fin.append_left F.curve (fun j t => τ j (0, unitPoint t)) i

/-- The further components are the meridians. -/
theorem withMeridians_curve_right {F : SpatialFramedLink}
    {τ : Fin F.numComponents → ℝ × ℂ → E3} (h : F.toLink.IsOpenTubeFamily τ)
    (i : Fin F.numComponents) :
    (withMeridians h).curve (Fin.natAdd F.numComponents i) = fun t => τ i (0, unitPoint t) :=
  Fin.append_right F.curve (fun j t => τ j (0, unitPoint t)) i

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

omit [T2Space M] in
/-- The meridian of a tube links its core once, with a sign, and no other core. -/
theorem exists_linkingNumber_meridian (g : F.toLink.IsSurgeryGluing o τ ψ σ) :
    ∃ ε : Fin F.numComponents → ℤ, (∀ i, ε i * ε i = 1) ∧
      ∀ i l, Canon.linkingNumber (g.tubes.areDisjointLoops_tubeMeridian i l) =
        if l = i then ε i else 0 := by
  have key : ∀ i, ∃ e : ℤ, e * e = 1 ∧ ∀ l,
      Canon.linkingNumber (g.tubes.areDisjointLoops_tubeMeridian i l) = if l = i then e else 0 :=
    fun i => (preservesOrientationAt_or_neg (o := SolidTorus.coverManifoldOrientation)
      (o' := standardOrientation 3) (f := τ i) (x := 0)
      (by rw [differential, mfderiv_eq_fderiv]; exact g.tubes.deriv_bijective i 0)).elim
        (fun h => ⟨1, by norm_num, fun l => g.tubes.linkingNumber_tubeMeridian_of_positive h _⟩)
        fun h => ⟨-1, by norm_num, fun l => g.tubes.linkingNumber_tubeMeridian_of_negative h _⟩
  choose ε hε h using key
  exact ⟨ε, hε, h⟩

/-- **Framed meridians avoiding given curves of the surgery.** -/
theorem exists_meridians_avoiding (g : F.toLink.IsSurgeryGluing o τ ψ σ) {ι : Type*} [Finite ι]
    {k : ι → ℝ → M} (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j))
    (hper : ∀ j, Periodic (k j) 1) :
    ∃ (K : SpatialFramedLink) (h : K.IsApart F) (ν : Fin K.numComponents ≃ Fin F.numComponents)
      (ε : Fin K.numComponents → ℤ), (∀ i, ε i * ε i = 1) ∧
        (∀ i l, loopLinking h i l = if l = ν i then ε i else 0) ∧
        ∀ i t j s, k j s ≠ ψ (toSphereThree (K.curve i t)) := by
  obtain ⟨v, hv, -⟩ := exists_framingNumber_eq_apply (withMeridians g.tubes) fun _ => 0
  obtain ⟨Φ, hfix, hoff⟩ := g.exists_ambientIsotopy_avoiding (withMeridians g.tubes)
    (Fin.castAdd F.numComponents) (withMeridians_curve_left g.tubes) hk hper
  set G₁ := (⟨withMeridians g.tubes, v, hv⟩ : SpatialFramedLink).move Φ with hG
  let q : Fin F.numComponents ↪ Fin G₁.numComponents :=
    ⟨Fin.natAdd F.numComponents, Fin.natAdd_injective _ _⟩
  have hq : ∀ i : Fin F.numComponents, Fin.natAdd F.numComponents i ∉
      range (Fin.castAdd F.numComponents (n := F.numComponents)) := fun i ⟨l, hl⟩ => by
    have := congrArg Fin.val hl
    simp at this
    omega
  have hcur : ∀ l : Fin F.numComponents, G₁.curve (Fin.castAdd F.numComponents l) = F.curve l :=
      fun l => funext fun t => by
    show Φ.toFun 1 ((withMeridians g.tubes).curve (Fin.castAdd F.numComponents l) t) = _
    rw [withMeridians_curve_left, hfix]
  have hap : (G₁.selectComponents q).IsApart F := fun i l s t e =>
    (hoff _ (hq i) s).1 (mem_iUnion.2 ⟨l, t, e.symm⟩)
  obtain ⟨ε, hε, hlk⟩ := exists_linkingNumber_meridian g
  refine ⟨G₁.selectComponents q, hap, Equiv.refl _, ε, hε, fun (i : Fin F.numComponents) l => ?_,
    fun i t j s => (hoff _ (hq i) t).2 j s⟩
  have hne : Fin.natAdd F.numComponents i ≠ Fin.castAdd F.numComponents l :=
    fun e => hq i ⟨l, e.symm⟩
  have hmove := Link.linkingNumber_eq_of_isotopy (L := withMeridians g.tubes) (L' := G₁.toLink)
    (Equiv.refl _) Φ (fun _ => .id) (fun _ _ => rfl) hne
  have hne' : Fin.castAdd F.numComponents i ≠
      Fin.natAdd (G₁.selectComponents q).numComponents l := fun e => by
    have h1 : (i : ℕ) = F.numComponents + (l : ℕ) := congrArg Fin.val e
    have := i.isLt
    omega
  unfold loopLinking SpatialFramedLink.linkingMatrix
  erw [dif_neg hne']
  refine Eq.trans ?_ (hlk i l)
  have key : ∀ {a b a' b' : ℝ → E3} (hab : AreDisjointLoops a b) (hab' : AreDisjointLoops a' b'),
      a = a' → b = b' → Canon.linkingNumber hab = Canon.linkingNumber hab' := by
    rintro a b a' b' hab hab' rfl rfl
    rfl
  refine ((key _ _ ?_ ?_).trans hmove).trans (key _ _ ?_ ?_)
  · exact join_curve_left hap i
  · exact (join_curve_right hap l).trans (hcur l).symm
  · exact withMeridians_curve_right g.tubes i
  · exact withMeridians_curve_left g.tubes l

end Canon.SpinModular

end
