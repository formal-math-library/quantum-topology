import Canon.Bridge.Proofs.SpinModular.DegreeBlowDown
import Canon.Bridge.Proofs.SpinModular.FrameClasses.Surgery
import Canon.Bridge.Proofs.SpinModular.Link.Invariance
import Canon.Bridge.Proofs.SpinModular.Link.Meridians
import Canon.Bridge.Proofs.SpinModular.Link.Transport

/-!
# Graded values of one frame class in two surgeries

A frame class of a manifold with values `v` and `v'` in two surgeries has one graded value, as
soon as the values beside corresponding loops agree: the exponent of a meridian of the first link
and that of the loop carried from it are both the class on their frames less `c`.

## Main results

* `Canon.SpinModular.apply_frameCurve_eq_loopExponent`
* `Canon.SpinModular.gradedValue_eq_of_loopValues_of_class`
-/

noncomputable section

open CategoryTheory MonoidalCategory Function Set
open scoped Manifold ContDiff

universe v u

namespace Canon.SpinModular

open RibbonValue _root_.SpinModular

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {G : Type*} [AddCommGroup G] {c : G}
  {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {s : singularHomology 1 (PositiveFrames o 3) →+ G}
  {v : Fin F.numComponents → G}

omit [T2Space M] in
/-- On the frames of a loop off the link a class with surgery values `v` is `c` plus the exponent
of the loop. -/
theorem apply_frameCurve_eq_loopExponent (hv : HasSurgeryValues F ψ c s v)
    {K : SpatialFramedLink} (h : K.IsApart F) (i : Fin K.numComponents)
    {γ : C(Circle, PositiveFrames o 3)} (hγ : K.IsFrameCurve (ψ ∘ toSphereThree) i γ) :
    s (closedCurveClass γ) = c + loopExponent h c v i := by
  have hoff : ∀ t, K.curve i t ∉ F.toLink.image := fun t hm => by
    obtain ⟨l, u, hu⟩ := mem_iUnion.1 hm
    exact h i l t u hu.symm
  have hne : ∀ l : Fin F.numComponents,
      Fin.castAdd F.numComponents i ≠ Fin.natAdd K.numComponents l := fun l e => by
    have h1 : (i : ℕ) = K.numComponents + (l : ℕ) := congrArg Fin.val e
    have := i.isLt
    omega
  rw [hv K i hoff γ hγ (loopLinking h i) fun l => ?_, loopExponent, add_smul, one_smul, add_assoc]
  unfold loopLinking SpatialFramedLink.linkingMatrix
  erw [dif_neg (hne l)]
  refine (linkingNumber_cast _).trans ?_
  erw [SpatialFramedLink.join_curve_left h i, SpatialFramedLink.join_curve_right h l]

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep]
  [Fintype (SimpleClass C)] {deg : SimpleClass C → G}
  {F' : SpatialFramedLink} {τ' : Fin F'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → M}
  {σ' : Fin F'.numComponents → ℝ × ℂ → M} {v' : Fin F'.numComponents → G}

/-- **One class in two surgeries has one graded value**, the values beside carried loops being
equal. -/
theorem gradedValue_eq_of_loopValues_of_class [Fintype G] (hS : IsUnit (sMatrix ℂ C))
    (hdeg : IsDegree ℂ deg) (J : AddChar G ℂ → SimpleClass C)
    (hJ : ∀ χ, IsBraidingClass deg χ (J χ)) (hd : ∀ χ, deg (J χ) = 0)
    (hθ : ∀ χ, twistScalar ℂ (J χ).rep = χ c) (D : ℂ)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (hτ' : F'.toLink.HasTubeFramings τ' F'.framingNumber)
    (g' : F'.toLink.IsSurgeryGluing o τ' ψ' σ')
    (hval : ∀ (K K' : SpatialFramedLink), K.IsApart F → K'.IsApart F' →
      ∀ (e : Fin K.numComponents ≃ Fin K'.numComponents),
      (∀ i t, tangentMap (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree) (K'.toFramedLink.band (e i) t) =
        tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (K.toFramedLink.band i t)) →
      ∀ col : Fin K.numComponents → SimpleClass C,
        linkNorm (C := C) D F * valueWithLoops ℂ (withLoops (emptyGraph C) K.toFramedLink
            (fun i => (col i).rep) (disjoint_emptyGraph _)) F.toFramedLink
            (fun s : SimpleClass C => s.rep) (fun _ s => qdim ℂ s.rep) =
          linkNorm (C := C) D F' * valueWithLoops ℂ (withLoops (emptyGraph C) K'.toFramedLink
            (fun i => (col (e.symm i)).rep) (disjoint_emptyGraph _)) F'.toFramedLink
            (fun s : SimpleClass C => s.rep) (fun _ s => qdim ℂ s.rep))
    (hs : ∀ γ : C(Circle, PositiveFrames o 3), IsPlaneTurn γ → s (closedCurveClass γ) = c)
    (hv : HasSurgeryValues F ψ c s v) (hv' : HasSurgeryValues F' ψ' c s v') :
    gradedValue ℂ D deg F v = gradedValue ℂ D deg F' v' := by
  classical
  have hc : c + c = 0 := add_self_eq_zero_of_twistScalar (by convert hS) hdeg J hJ c hd hθ
  let k : Fin F'.numComponents ⊕ Unit → ℝ → M :=
    Sum.elim (fun j u => σ' j (u, 0)) fun _ _ => ψ' SphereThree.northPole
  have hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j) := by
    rintro (j | u)
    · exact fun t => (g'.solid_localDiffeomorph j (t, 0)).contMDiffAt.comp t
        (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
    · exact contMDiff_const
  have hper : ∀ j, Periodic (k j) 1 := by
    rintro (j | u) t
    · exact g'.solid_periodic j t 0
    · rfl
  obtain ⟨K, h, ν, ε, hε, hlk, havoid⟩ := exists_meridians_avoiding g hk hper
  have hoff : ∀ i t, K.curve i t ∉ F.toLink.image := fun i t hm => by
    obtain ⟨l, u, hu⟩ := mem_iUnion.1 hm
    exact h i l t u hu.symm
  obtain ⟨K', h', e, hcar⟩ := exists_carried_loops g g' K hoff
    (fun i t j u => havoid i t (.inl j) u) fun i t => havoid i t (.inr ()) 0
  -- a class with values on both links has the same exponents on corresponding loops
  have hexp : ∀ (r : singularHomology 1 (PositiveFrames o 3) →+ G) (x : Fin F.numComponents → G)
      (y : Fin F'.numComponents → G), HasSurgeryValues F ψ c r x → HasSurgeryValues F' ψ' c r y →
      ∀ i, loopExponent h' c y (e i) = loopExponent h c x i := fun r x y hx hy i => by
    obtain ⟨γ, hγ⟩ := SpatialFramedLink.exists_isFrameCurve g K i (hoff i)
    have h1 := apply_frameCurve_eq_loopExponent hx h i hγ
    have h2 := apply_frameCurve_eq_loopExponent hy h' (e i)
      ((isFrameCurve_iff_of_carried (hcar i) γ).2 hγ)
    exact add_left_cancel (h2.symm.trans h1)
  refine gradedValue_eq_of_loopValues hS hdeg J hJ hd hθ D h h' e ν ε hε hlk
    (hval K K' h h' e fun i t => (hcar i t).2) v v' (hexp s v v' hv hv') fun w hw hwe => ?_
  -- the class with the values `w` on the second link is `s`
  have hw' : ∀ i, ∑ l, F'.linkingMatrix i l • w l = F'.linkingMatrix i i • c := fun i => by
    have hii : F'.linkingMatrix i i = F'.framingNumber i := dif_pos rfl
    rw [eq_neg_of_add_eq_zero_left (hw i), hii, ← smul_neg, neg_eq_of_add_eq_zero_left hc]
  obtain ⟨r, ⟨hr, hrw⟩, -⟩ := existsUnique_class_surgeryValues hc hτ' g' hw'
  obtain ⟨x, ⟨hx, -⟩, -⟩ := existsUnique_surgeryValues hc hr hτ g
  have hxv : x = v := funext fun l => by
    have h1 := (hexp r x w hx hrw (ν.symm l)).symm.trans (hwe (ν.symm l))
    simp only [loopExponent, add_right_inj, hlk, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Equiv.apply_symm_apply] at h1
    have h2 := congrArg (ε (ν.symm l) • ·) h1
    simpa only [smul_smul, hε, one_smul] using h2
  obtain ⟨v₀, ⟨hv₀, hv₀eq⟩, huv⟩ := existsUnique_surgeryValues hc hs hτ g
  have hvv : v = v₀ := by
    obtain ⟨a, ha, huniq⟩ := existsUnique_linkingValues g.tubes
      (s.comp (singularHomologyMap 1 g.exteriorFrame))
    exact (huniq v ((hasSurgeryValues_iff hc hs g).1 hv)).trans
      (huniq v₀ ((hasSurgeryValues_iff hc hs g).1 hv₀)).symm
  subst hxv
  obtain ⟨s₀, -, hsu⟩ := existsUnique_class_surgeryValues hc hτ g (v := x)
    (by rw [hvv]; exact hv₀eq)
  have hrs : r = s := (hsu r ⟨hr, hx⟩).trans (hsu s ⟨hs, hv⟩).symm
  subst hrs
  obtain ⟨a, -, huniq⟩ := existsUnique_linkingValues g'.tubes
    (r.comp (singularHomologyMap 1 g'.exteriorFrame))
  exact (huniq w ((hasSurgeryValues_iff hc hs g').1 hrw)).trans
    (huniq v' ((hasSurgeryValues_iff hc hs g').1 hv')).symm

end Canon.SpinModular

end
