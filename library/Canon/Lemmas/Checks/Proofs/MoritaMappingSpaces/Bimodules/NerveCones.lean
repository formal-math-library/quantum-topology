import Canon.Bridge.Proofs.InfinityCat.NerveCone.FibreColimit
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.CoCartesianEdges
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.FibreColimits
import Canon.Lemmas.InfinityCat.GoodDeltaFibres
import Canon.Lemmas.InfinityCat.KanExtension.RimFamily

/-!
# Colimit cones of bimodules

A cone of bimodules between two algebras is a colimit cone relative to the projection as soon as its
values at the objects over the interval, besides the two ends, are colimit cones.  If the
infinity-category that contains the bimodules has small sifted colimits and its tensor products
preserve them, then every small sifted diagram of bimodules over an object of `Δᵐ` has such a cone.

## Main results

* `Checks.MoritaMapping.isColimitOver_proj`
* `Checks.MoritaMapping.exists_isColimitOver_proj`
* `Checks.MoritaMapping.exists_isColimitOver_proj_of_isGoodDeltaMonoidal`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat InfinityCat

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}
  {K : Type u} [Category.{0} K]

/-- **Colimit cones of bimodules are computed at the objects over the interval.** -/
theorem isColimitOver_proj [InnerFibration p] (hA : A ≫ p = 𝟙 _) (hB : B ≫ p = 𝟙 _)
    {F : nerve (Join K (Fin 1)) ⟶ (deltaBimodules p A B : SSet.{u})}
    (hF : ∀ ζ : interval.{u} _⦋0⦌, ζ ∉ intervalEnds.obj _ →
      NerveCone.IsColimitOver p (lift (SSet.const ζ) (𝟙 _) ≫ family F)) :
    NerveCone.IsColimitOver (deltaBimodules.proj p A B) F := by
  intro r f w hfw hf
  let T := nerve (Join K (Fin (r + 2)))
  let R := NerveCone.rim K (r + 1)
  let E := intervalEnds.{u}
  obtain ⟨G, hG, hGR, -, hext⟩ := exists_extension_of_family hA hB R f w hfw
  have hE : Subcomplex.range (E.ι ▷ T) ≤ familyBoundary R := by
    rintro d _ ⟨⟨z, x⟩, rfl⟩
    exact mem_familyBoundary_iff.2 (Or.inr z.2)
  obtain ⟨F', hF'E, hF'R, hF'p⟩ := exists_family_extension_of_isInitialOver (q := p) (j := R.ι) E
    (interval.{u} ◁ w ≫ intervalBase.{u} m) (Subcomplex.lift _ hE ≫ G) (family f)
    (by rw [Category.assoc, hG]; rfl) (by rw [family_comp, hfw]; rfl)
    (by
      ext d ⟨z, x⟩
      exact hGR d (z.1, x.1) x.2)
    (fun ζ hζ => by
      have h : NerveCone.toRim r ≫ lift (SSet.const ζ) (𝟙 _) ≫ family f =
          lift (SSet.const ζ) (𝟙 _) ≫ family F := by
        rw [← hf, family_precomp]
        rfl
      obtain ⟨z, hz, hzp⟩ := hF ζ hζ r (lift (SSet.const ζ) (𝟙 _) ≫ family f)
        (lift (SSet.const ζ) (𝟙 _) ≫ interval.{u} ◁ w ≫ intervalBase.{u} m)
        (by rw [Category.assoc, family_comp, hfw]; rfl) h
      refine ⟨z, hz, hzp, NerveCone.isInitialOver_restrictOver_rim ?_⟩
      have h' := hF ζ hζ
      rw [← h, ← hz] at h'
      exact h')
    fun n b _ hb h => absurd (mem_intervalEnds_of_first h) hb
  obtain ⟨g, -, hg, hgw⟩ := hext F' (by
    ext d ⟨⟨ζ, x⟩, h⟩
    obtain h' | h' := mem_familyBoundary_iff.1 h
    · exact (congrArg (fun φ => φ.app d (ζ, ⟨x, h'⟩)) hF'R).trans (hGR d (ζ, x) h').symm
    · exact congrArg (fun φ => φ.app d (⟨ζ, h'⟩, x)) hF'E) hF'p
    fun e t ht => absurd (NerveCone.vertex_mem_rim t) ht
  exact ⟨g, hg, hgw⟩

open relativeCones relativeDiagrams

/-- **Sifted diagrams of bimodules have colimit cones** over every object of `Δᵐ`, which are
computed at the objects over the interval. -/
theorem exists_isColimitOver_proj (hp : IsCoCartesianFibration p) (hA : A ≫ p = 𝟙 _)
    (hB : B ≫ p = 𝟙 _) (hK : IsSifted (nerve K))
    (hcol : ∀ s, HasColimitsOfShape (nerve K) (fibre p s : SSet.{u}))
    (hpres : ∀ {s t : (NDelta.{u} (m + 1)) _⦋0⦌} (f : Edge s t)
      (F : (fibre p s : SSet.{u}) ⟶ fibre p t), IsAssociatedFunctor p f F →
        PreservesColimitsOfShape (nerve K) F)
    {J : (NDelta.{u} m) _⦋0⦌} (E : nerve K ⟶ (fibre (deltaBimodules.proj p A B) J : SSet.{u})) :
    ∃ F : nerve (Join K (Fin 1)) ⟶ (fibre (deltaBimodules.proj p A B) J : SSet.{u}),
      nerveMap (Join.inclLeft K (Fin 1)) ≫ F = E ∧
        NerveCone.IsColimitOver (deltaBimodules.proj p A B) (F ≫ (fibre _ J).ι) ∧
          ∀ ζ, NerveCone.IsColimitOver p
            (lift (SSet.const ζ) (𝟙 _) ≫ family (F ≫ (fibre _ J).ι)) := by
  have := hp.1
  have := innerFibration_proj hA hB
  let q := deltaBimodules.proj p A B
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨d, hd, hdb⟩ := relativeDiagrams.exists_hom (p := q) (L := nerve K) (T := Δ[0])
    (fst _ _ ≫ E ≫ (fibre q J).ι) (SSet.const J) (by
      rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const, comp_const])
  obtain ⟨z, hz, -, hzc⟩ := exists_isInitialOver_proj hp hA hB hK hcol
    (fun f => (hp.exists_isAssociatedFunctor f).imp fun F hF => ⟨hF, hpres f F hF⟩) (d.app _ pt)
  -- the cone lies in the fibre
  have hz₀ : ι₀ ≫ coneAt z = E ≫ (fibre q J).ι := by
    have h₁ := diagram_comp_toDiagrams (p := q) (L := nerve K) (𝟙 _)
    rw [Category.id_comp, ← Category.comp_id (toDiagrams q (nerve K)), diagram_natural] at h₁
    rw [coneAt, ι₀_comp_assoc, ← h₁, lift_whiskerLeft_assoc, const_comp, hz, ← const_comp,
      ← lift_whiskerLeft_assoc, ← diagram_natural, Category.comp_id, hd, lift_fst_assoc,
      Category.id_comp]
  have hzq : q.app _ (apexAt z) = J := by
    have h₁ := base_comp_toDiagrams (p := q) (L := nerve K) (𝟙 _)
    refine (congrArg (fun φ => φ.app _ z) h₁).symm.trans ?_
    refine (congrArg ((relativeDiagrams.base (𝟙 _)).app _) hz).trans ?_
    exact (congrArg (fun φ => φ.app _ pt) hdb).trans (InfinityCat.const_app_vertex _ _)
  let h : nerve K ⊗ Δ[1] ⟶ (fibre q J : SSet.{u}) := Subcomplex.lift (coneAt z)
    (range_le_fibre _ _ _ (by
      rw [coneAt, Category.assoc, cone_comp, ← Category.assoc, whiskerRight_fst, Category.assoc,
        lift_snd_assoc, const_comp, comp_const, ← hzq]
      rfl))
  let x : (fibre q J : SSet.{u}) _⦋0⦌ := ⟨apexAt z, (vertex_mem_fibre_iff q J _).2 hzq⟩
  have : Quasicategory (fibre q J : SSet.{u}) := quasicategory_fibre q _
  obtain ⟨F, hF, hFx, hFc⟩ := NerveCone.exists_cone h x (by
    rw [← cancel_mono (fibre q J).ι, Category.assoc, Subcomplex.lift_ι, const_comp]
    change ι₁ ≫ coneAt z = SSet.const (apexAt z)
    rw [coneAt, ι₁_comp_assoc, ι₁_cone, lift_snd_assoc, apex, Category.id_comp, const_comp])
  -- the values of the cone
  have hv (ζ) : NerveCone.IsColimitOver p
      (lift (SSet.const ζ) (𝟙 _) ≫ family (F ≫ (fibre q J).ι)) := by
    obtain ⟨s, hs⟩ := nerveEquiv.symm.surjective ((intervalBase.{u} m).app _ (ζ, J))
    let v : (fibre q J : SSet.{u}) ⟶ (fibre p (nerveEquiv.symm s) : SSet.{u}) :=
      Subcomplex.lift (lift (SSet.const ζ) (𝟙 _) ≫ family (fibre q J).ι) (range_le_fibre _ _ _ (by
        rw [Category.assoc, family_comp, fibre_ι_comp, hs, lift_whiskerLeft_assoc]
        exact const_comp (X := (fibre q J : SSet.{u})) (Y := interval.{u} ⊗ NDelta.{u} m) (ζ, J)
          (intervalBase.{u} m)))
    have hvι {T : SSet.{u}} (g : T ⟶ (fibre q J : SSet.{u})) : g ≫ v ≫ (fibre p _).ι =
        lift (SSet.const ζ) (𝟙 _) ≫ family (g ≫ (fibre q J).ι) := by
      rw [family_precomp]
      rfl
    have : Quasicategory (fibre p (nerveEquiv.symm s) : SSet.{u}) := quasicategory_fibre p _
    have h₁ : IsColimitCocone (h ≫ v) (v.app _ x) := hzc ζ _ _ _ (by
      refine Eq.trans ?_ (coneAt_app (coneFamily (𝟙 _)) (ζ, z)).symm
      rw [Category.assoc, hvι, Subcomplex.lift_ι, cone_coneFamily, coneAt, family_precomp]
      rfl) (by
      refine Eq.trans ?_ (congrArg (fun φ => φ.app _ (ζ, z)) (apex_coneFamily (𝟙 _))).symm
      exact congrArg (fun y => (family (fibre q J).ι).app _ (y, x))
        (InfinityCat.const_app_vertex ζ x))
    have h₂ := NerveCone.isColimitOver_of_isColimitCocone_fibre hp (s := s) (K := K)
      (fun φ G hG => hpres _ _ hG) (F := F ≫ v) ((congrArg (IsColimitCocone _)
        (congrArg (v.app _) hFx)).mpr (hFc v h₁))
    exact (congrArg (NerveCone.IsColimitOver p) ((Category.assoc _ _ _).trans (hvι F))).mp h₂
  refine ⟨F, hF.trans ((cancel_mono (fibre q J).ι).1 ?_), isColimitOver_proj hA hB fun ζ _ => hv ζ,
    hv⟩
  rw [Category.assoc, Subcomplex.lift_ι, hz₀]

/-- **Small sifted diagrams of bimodules in a good infinity-category have colimit cones** over every
object of `Δᵐ`. -/
theorem exists_isColimitOver_proj_of_isGoodDeltaMonoidal {C : SSet.{u + 1}}
    {p : C ⟶ NDelta.{u + 1} (m + 1)} (hp : IsGoodDeltaMonoidal.{u} (m + 1) p)
    {A B : NDelta.{u + 1} (m + 1) ⟶ C} (hA : A ≫ p = 𝟙 _) (hB : B ≫ p = 𝟙 _)
    {K : Type (u + 1)} [Category.{0} K] (hsmall : ∀ n, Small.{u} ((nerve K).obj n))
    (hK : IsSifted (nerve K)) {J : (NDelta.{u + 1} m) _⦋0⦌}
    (E : nerve K ⟶ (fibre (deltaBimodules.proj p A B) J : SSet.{u + 1})) :
    ∃ F : nerve (Join K (Fin 1)) ⟶ (fibre (deltaBimodules.proj p A B) J : SSet.{u + 1}),
      nerveMap (Join.inclLeft K (Fin 1)) ≫ F = E ∧
        NerveCone.IsColimitOver (deltaBimodules.proj p A B) (F ≫ (fibre _ J).ι) ∧
          ∀ ζ, NerveCone.IsColimitOver p
            (lift (SSet.const ζ) (𝟙 _) ≫ family (F ≫ (fibre _ J).ι)) := by
  obtain ⟨hcol, hpres⟩ := ((isGoodDeltaMonoidal_iff_transports (Nat.succ_ne_zero m)).1 hp).2 _
    hsmall hK
  exact exists_isColimitOver_proj hp.1.isCoCartesianFibration hA hB hK hcol hpres E

end Checks.MoritaMapping

end
