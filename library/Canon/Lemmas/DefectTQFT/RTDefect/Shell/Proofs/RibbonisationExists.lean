/-
The ribbonisations of the shells of decorated spheres exist.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.IsoBraid
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.DrawnCylinderMap
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.HalfTwists
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.PieceDrawings
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.UniqueShellMap

/-!
# Every shell has a ribbonisation

Up to isotopy a map of a decorated sphere is a product of half twists of the punctures.  This
product has a diffeomorphism of the smooth sphere.  The ribbonisation of the shell is the cylinder
over the sphere with the lines and the strands of the walls, read through this diffeomorphism.

## Main results

* `DefectTQFT.RTDefect.IsEquatorChart.isDrawnAs`: the diffeomorphism of a map.
* `DefectTQFT.RTDefect.exists_isShellRibbonisation`: **every shell has a ribbonisation.**
-/

open ComplementaryLemmas.RTDefect BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory Set
  TensorCat
open BordismPresentation.ModularFunctor FurtherNotions.RTDefect
open _root_.DefectTQFT.RTDefect.MappingCylinder
open Braid (BraidGroup)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {h : IsEquator d left right back} {f : d.sphere.Space ≃ₜ d.sphere.Space}
  {u : FreeGroup (Fin (size d.marks - 1))}

/-- A map of the decorated sphere is isotopic to a product of half twists.  Then the diffeomorphisms
that represent this product are drawings of the map. -/
theorem IsEquatorChart.isDrawnAs {c : d.sphere.Space ≃ₜ OnePoint ℂ} (hc : IsEquatorChart h c)
    (hu : Homeomorph.IsotopicThrough (Homeomorph.preserving (((↑) : ℂ → OnePoint ℂ) ''
      Braid.SphereMotion.natPoints (size d.marks))) ((c.symm.trans f).trans c)
        (exchangeWord _ u).onePointCongr)
    {S : ParametrizedSurface} {Q : StandardSphere S (size d.marks)}
    {g : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier}
    (hg : (wordModel Q).Represents (wordModel Q) (twistDisc Q u) g) : IsDrawnAs h f g := by
  obtain ⟨G, hb, h₀, h₁, hm⟩ := represents_iff.1 hg
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ⟩ := Homeomorph.isotopicThrough_iff.1 hu
  let e := rowChart (size d.marks)
  let F : C(unitInterval × (ClosedOrientedManifold.sphere 2).carrier,
      (ClosedOrientedManifold.sphere 2).carrier) :=
    ⟨fun p => e (Φ (p.1, e.symm p.2)), by fun_prop⟩
  have hF (t z) : F (t, e z) = e (Φ (t, z)) :=
    congrArg (fun z => e (Φ (t, z))) (e.symm_apply_apply z)
  have hFG (x) : F (1, x) = G (0, x) := by
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [hF, hΦ₁, h₀]
  have hFb (t) : Function.Bijective fun x => F (t, x) := by
    obtain ⟨k, -, hk⟩ := hΦ t
    have h : (fun x => F (t, x)) = e ∘ k ∘ e.symm := funext fun x => congrArg e (hk _).symm
    exact h ▸ e.bijective.comp (k.bijective.comp e.symm.bijective)
  have hFm (t) (i : Fin (size d.marks)) : F (t, e (i : ℂ)) = F (0, e (i : ℂ)) := by
    rw [hF, hF]
    refine congrArg e (isPreconnected_univ.constant_of_mapsTo
      (T := ((↑) : ℂ → OnePoint ℂ) '' Braid.SphereMotion.natPoints (size d.marks))
      (((finite_range _).image _).isDiscrete)
      (f := fun t : unitInterval => Φ (t, ((i : ℂ) : OnePoint ℂ))) (by fun_prop) (fun t _ => ?_)
      (mem_univ t) (mem_univ 0))
    obtain ⟨k, hk, hkx⟩ := hΦ t
    exact mem_of_eq_of_mem (hkx _).symm
      ((hk : k '' (((↑) : ℂ → OnePoint ℂ) '' _) = _).subset ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩)
  -- one isotopy after the other
  let p (φ : C((ClosedOrientedManifold.sphere 2).carrier,
      (ClosedOrientedManifold.sphere 2).carrier)) : Prop :=
    Function.Bijective φ ∧ ∀ i : Fin (size d.marks), φ (e (i : ℂ)) = F (0, e (i : ℂ))
  let F' : ContinuousMap.HomotopyWith ⟨fun x => F (0, x), by fun_prop⟩
      ⟨fun x => G (0, x), by fun_prop⟩ p := ⟨⟨F, fun _ => rfl, hFG⟩, fun t => ⟨hFb t, hFm t⟩⟩
  let G' : ContinuousMap.HomotopyWith ⟨fun x => G (0, x), by fun_prop⟩ ⟨g, g.continuous⟩ p :=
    ⟨⟨G, fun _ => rfl, h₁⟩, fun t => ⟨hb t, fun i =>
      ((hm i).self_of_nhds t).trans ((hFG _).symm.trans (hFm 1 i))⟩⟩
  have hp := (F'.trans G').prop
  refine ⟨c, (F'.trans G').toContinuousMap, hc, fun t => (hp t).1, fun x => ?_,
    (F'.trans G').apply_one, fun t i => ((hp t).2 i).trans ((hp 0).2 i).symm⟩
  refine ((F'.trans G').apply_zero _).trans ((hF 0 _).trans ?_)
  rw [hΦ₀]
  exact congrArg (fun x => e (c (f x))) (c.symm_apply_apply x)

variable [LeftRigidCategory (regionProduct E d.regions).carrier]

/-- The half twists of a word keep the colours of the punctures.  If the map `f` of the decorated
sphere is isotopic to their product, then its shell has a ribbonisation. -/
theorem exists_isPuncturedRibbonisation {π : Equiv.Perm (Puncture d.marks)}
    {r : Puncture d.marks → ℤ} {ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj}
    (hu : ∀ i, endRow d (BraidGroup.toPerm _ (FreeGroup.lift BraidGroup.σ u) i) = endRow d i)
    (hf : 0 < size d.marks → HasRibbonBraid h f (FreeGroup.lift BraidGroup.σ u) π r ∧
      ∃ c, IsEquatorChart h c ∧ Homeomorph.IsotopicThrough (Homeomorph.preserving
        (((↑) : ℂ → OnePoint ℂ) '' Braid.SphereMotion.natPoints (size d.marks)))
          ((c.symm.trans f).trans c) (exchangeWord _ u).onePointCongr)
    (hρ : ∀ b i, (d.strand b i).IsTurn (r ⟨b, i⟩) (ρ b i)) :
    ∃ W, IsPuncturedRibbonisation h f W := by
  obtain ⟨S, ⟨Q⟩⟩ := BordismPresentation.GenusZero.exists_standardSphere (size d.marks)
  obtain ⟨g, hg⟩ := exists_represents Q u
  obtain ⟨G, rfl⟩ := exists_surfaceIso hg hu
  obtain ⟨ls, es, hls⟩ := exists_pieceDrawings h
  let T := (Equiv.ofBijective _ (bijective_place (marks := d.marks))).piCongrLeft
    (fun i => endRow d i ⟶ endRow d i) fun q =>
      eqToHom (congrArg (endObj StrandLabel.obj) (ends_place q)) ≫
        bentTurn StrandLabel.obj (q.1, d.strand q.1 q.2) (ρ q.1 q.2) ≫
          eqToHom (congrArg (endObj StrandLabel.obj) (ends_place q)).symm
  refine ⟨_, _, π, r, ρ, T, ls, es, G.toDiffeomorph, fun hN => ?_, movesLike_iff.2 ⟨u, rfl, hg⟩, hρ,
    fun q => Equiv.piCongrLeft_apply_apply _ _ _ _, hls.1, hls.2.1, hls.2.2,
    (isDrawnCylinder_drawnCylinder (es.foldr .comp (rowCoupons (endRow d) T))).relabelOut G⟩
  obtain ⟨H, c, hc, hu⟩ := hf hN
  exact ⟨hc.isDrawnAs hu hg, H⟩

/-- The shells of a decorated sphere without punctures have ribbonisations. -/
theorem exists_isPuncturedRibbonisation_of_size (hN : size d.marks = 0) :
    ∃ W, IsPuncturedRibbonisation h f W :=
  exists_isPuncturedRibbonisation (u := 1) (π := 1) (r := 0) (ρ := fun _ _ => Iso.refl _)
    (fun i => by simp) (fun h => by omega) fun b i => (hN ▸ place ⟨b, i⟩).elim0

/-- A map that keeps the punctures has a ribbonisation of its shell. -/
theorem HasRibbonBraid.exists_isPuncturedRibbonisation {β : BraidGroup (size d.marks)}
    {π : Equiv.Perm (Puncture d.marks)} {r : Puncture d.marks → ℤ} (H : HasRibbonBraid h f β π r)
    (hf : f ∈ decoratedGroup d.sphere) (hiso : Homeomorph.IsotopicThrough ⊤ 1 f) :
    ∃ W, IsPuncturedRibbonisation h f W := by
  obtain hN | hN := Nat.eq_zero_or_pos (size d.marks)
  · exact exists_isPuncturedRibbonisation_of_size hN
  obtain ⟨c, t, ε, hc⟩ := exists_isRadialChart h hN
  obtain ⟨u, r', hu, H'⟩ := hc.exists_hasRibbonBraid hiso hf.1 (fun q => ⟨(H.1 q).1, (H.1 q).2.1⟩)
    H.2.1
  obtain ⟨r'', H'', ρ, hρ⟩ := H'.exists_isTurn hf
  exact RTDefect.exists_isPuncturedRibbonisation
    (fun i => congrArg (endObj StrandLabel.obj) (H''.ends_toPerm i))
    (fun _ => ⟨H'', c, hc.isEquatorChart, hu⟩) hρ

/-- **Every shell has a ribbonisation.** -/
theorem exists_isShellRibbonisation (h : IsEquator d left right back)
    (like : HasLikeWalls d.around d.sphere d.strand) (f : d.sphere.Iso d.sphere) :
    ∃ W, IsShellRibbonisation h f.toHomeomorph W := by
  obtain hN | hN := Nat.eq_zero_or_pos (size d.marks)
  · obtain ⟨W, hW⟩ := exists_isPuncturedRibbonisation_of_size (h := h) (f := f.toHomeomorph) hN
    exact ⟨W, _, .refl (toHomeomorph_mem_decoratedGroup f), hW⟩
  · obtain ⟨f', β, π, r, hf, H, -⟩ := exists_isotopic_hasRibbonBraid h hN like f
    obtain ⟨W, hW⟩ := H.exists_isPuncturedRibbonisation hf.mem_right
      ((isotopicThrough_top_of_iso (isDefectSphere_sphere h.toEquatorialSphere) f).trans
        (isotopicThrough_mono le_top hf))
    exact ⟨W, f', hf, hW⟩

end DefectTQFT.RTDefect

end
