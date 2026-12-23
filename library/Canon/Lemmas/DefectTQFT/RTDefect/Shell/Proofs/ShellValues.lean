/-
The states that the values of all shells fix.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.RibbonisationExists
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.RibbonisationMap

/-!
# The values of the shells of a decorated sphere

A ball with a decorated sphere as boundary is embedded into itself, and what remains of it without
the image is a shell.  A Reshetikhin–Turaev theory assigns to the shell the map of a ribbonisation
of it.  The vectors that all these maps fix are the states of the invariant labels.

## Main definitions and results

* `DefectTQFT.RTDefect.IsRibbonisation h e H W`: `W` is a ribbonisation of the shell `H`.
* `DefectTQFT.RTDefect.exists_isRibbonisation`: every shell has a ribbonisation.
* `DefectTQFT.RTDefect.forall_map_eq_iff`: the vectors that the values of all shells fix.
-/

open ComplementaryLemmas.RTDefect BordismB CategoryTheory DGGPR MonoidalCategory FurtherNotions.RTDefect
  TensorCat
open Braid (BraidGroup)

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {h : IsEquator d left right back}

open _root_.DefectTQFT.RTDefect.MappingCylinder

/-- The identity of a decorated sphere has the trivial ribbon braid. -/
theorem hasRibbonBraid_refl (h : IsEquator d left right back) (hN : 0 < size d.marks) :
    HasRibbonBraid h (.refl _) 1 1 0 := by
  obtain ⟨c, hc, -⟩ := exists_isEquatorChart h hN
  have hid {a b : Unmarked (size d.marks)} (γ : Path.Homotopic.Quotient a b) :
      (Path.Homotopic.Quotient.refl a).trans (γ.map (.id _)) = γ :=
    (Path.Homotopic.Quotient.refl_trans _).trans (by
      induction γ using Path.Homotopic.Quotient.ind
      rfl)
  refine ⟨fun q => ⟨rfl, rfl, by simp⟩, fun q x hx => hx, c, .id _, .refl _, hc, fun a => by simp,
    fun w => ?_, fun q x₀ hx₀ => .of_forall fun x m u hu hx => ⟨⟨u, by simpa using hu, hx⟩, ?_⟩⟩
  · rw [map_one, MulAut.one_apply]
    exact (hid _).trans (Path.Homotopic.Quotient.trans_refl _).symm
  · intro a γ γ' ha h₁ h₂
    obtain rfl := h₁.eq (by simpa using h₂)
    rw [strand_one, wordPath_one]
    exact (hid γ).trans (Path.Homotopic.Quotient.refl_trans γ).symm

variable [LeftRigidCategory (regionProduct E d.regions).carrier]

variable {S : FurtherTheory.PointSphere (FurtherTheory.RTDefect.higherData P E)}

/-- The bordism `W` with a ribbon graph is a **ribbonisation** of the bordism `H` from the decorated
sphere `S` to itself, the mapping cylinder of a map `f` of the sphere.  The isomorphism `e` carries
`S` to the drawn sphere. -/
def IsRibbonisation (h : IsEquator d left right back) (e : S.1.complex.Iso d.sphere)
    (H : S.1 ⟶ S.1) (W : DecoratedCobordism (strandSphere d) (strandSphere d)) : Prop :=
  ∃ f : S.1.complex.Iso S.1.complex, H = FurtherTheory.PointDefects.isoHom f ∧
    IsShellRibbonisation h ((e.symm.trans f).trans e).toHomeomorph W

/-- **Every shell has a ribbonisation.** -/
theorem exists_isRibbonisation (h : IsEquator d left right back)
    (like : HasLikeWalls d.around d.sphere d.strand) (e : S.1.complex.Iso d.sphere) {H : S.1 ⟶ S.1}
    (hH : FurtherTheory.IsShell S H) : ∃ W, IsRibbonisation h e H W := by
  obtain ⟨f, rfl⟩ := ComplementaryLemmas.PointDefects.isShell_iff.1 hH
  obtain ⟨W, hW⟩ := exists_isShellRibbonisation h like ((e.symm.trans f).trans e)
  exact ⟨W, f, rfl, hW⟩

variable [IsAlgClosed k] {D : k} (Z : RTTheory k (regionProduct E d.regions).twist D)
  (M : CGP.UnitBall.Model)

/-- The cylinder over a decorated sphere acts by the strands along the walls. -/
theorem IsShellMap.apply_refl (hN : 0 < size d.marks) {φ : Z.obj (strandSphere d) ⟶ _}
    (H : IsShellMap Z M h (.refl _) φ) {ps : List (Module.End k _)}
    (hps : ∀ p, p ∈ ps ↔ IsPieceStrand h.toEquatorialSphere p) (u) :
    φ.hom (strandState Z M u) = strandState Z M (ps.prod u) := by
  obtain ⟨β, π, r, ρ, ps', g, ψ, hb, hρ, hps', hg, hψ, hu⟩ := H
  have h₁ : cylinderMap (β := 1) (fun i => by simp) (fun b i => Iso.refl (d.strand b i).obj)
      (ps.prod u) = ps.prod u := by
    have h (b) := FurtherTheory.RTDefect.orderedTensorHom_id fun i => (d.strand b i).obj
    rw [cylinderMap, Anyon.braidMor_one]
    simp [h]
  rw [hu, prod_eq_of_isPieceStrand hps' hps, strandState_cylinderMap Z M hb.ends_toPerm ρ hg hψ,
    hb.cylinderMap_eq Z.isModular.1.2 (hasRibbonBraid_refl h hN) hρ (fun b i => isTurn_zero _)
      hb.ends_toPerm fun i => by simp, h₁]

/-- **The vectors that the values of all shells fix** are the states of the invariant labels. -/
theorem forall_map_eq_iff (like : HasLikeWalls d.around d.sphere d.strand)
    (e : S.1.complex.Iso d.sphere) {ψ : Z.obj (strandSphere d)} :
    (∀ H, FurtherTheory.IsShell S H → ∀ W, IsRibbonisation h e H W → (Z.map W).hom ψ = ψ) ↔
      ∃ x : PointLabel h, x.IsInvariant like ∧ strandState Z M x.hom = ψ := by
  have key : (∀ H, FurtherTheory.IsShell S H → ∀ W, IsRibbonisation h e H W →
      (Z.map W).hom ψ = ψ) ↔ ∀ f : d.sphere.Iso d.sphere, ∀ W,
        IsShellRibbonisation h f.toHomeomorph W → (Z.map W).hom ψ = ψ := by
    constructor
    · intro H f W hW
      let f' := (e.trans f).trans e.symm
      have he : ((e.symm.trans f').trans e).toHomeomorph = f.toHomeomorph := Homeomorph.ext fun x =>
        (e.toHomeomorph.apply_symm_apply _).trans
          (congrArg f.toHomeomorph (e.toHomeomorph.apply_symm_apply x))
      exact H _ (ComplementaryLemmas.PointDefects.isShell_iff.2 ⟨f', rfl⟩) W ⟨f', rfl, by rwa [he]⟩
    · rintro H _ - W ⟨f, rfl, hW⟩
      exact H _ W hW
  rw [key]
  constructor
  · intro hψ
    obtain ⟨u, rfl⟩ := strandState_surjective Z M ψ
    let ps := (finite_isPieceStrand h.toEquatorialSphere).toFinset.toList
    have hps (p) : p ∈ ps ↔ IsPieceStrand h.toEquatorialSphere p := by simp [ps]
    have hu : ps.prod u = u := by
      obtain hN | hN := Nat.eq_zero_or_pos (size d.marks)
      · have h₁ : ps = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp => by
          obtain @⟨_, _, b, i, -⟩ := (hps p).1 hp
          exact absurd hN (Fin.pos (place ⟨b, i⟩)).ne'
        rw [h₁]
        rfl
      · let e := StratifiedComplex.Iso.refl d.sphere
        have he := toHomeomorph_mem_decoratedGroup e
        obtain ⟨W, hW⟩ := (hasRibbonBraid_refl h hN).exists_isPuncturedRibbonisation he (.refl ⟨⟩)
        exact strandState_injective Z M (((hW.isShellMap Z M hN).apply_refl Z M hN hps u).symm.trans
          (hψ e W ⟨_, .refl he, hW⟩))
    have h₁ := exists_label_iff_strand.2 (((prod_isPieceStrand hps).2 u).1 ⟨u, hu⟩)
    obtain ⟨y, hy⟩ := h₁
    obtain ⟨x, hx⟩ := PointLabel.exists_of_back (x := y) h fun b i m hm => by
      simp [EquatorialSphere.back, hm]
    refine ⟨x, ?_, by rw [hx, hy]⟩
    obtain hN | hN := Nat.eq_zero_or_pos (size d.marks)
    · exact x.isInvariant_of_size_eq_zero hN like
    refine (x.isInvariant_iff_isShell Z M like).2 fun H hH φ ⟨f, f', hf, hff, hφ⟩ => ?_
    obtain ⟨β, π, r, ρ, -, -, -, hb, -⟩ := id hφ
    obtain ⟨W, hW⟩ := hb.exists_isPuncturedRibbonisation hff.mem_right
      ((isotopicThrough_top_of_iso (isDefectSphere_sphere h.toEquatorialSphere) f).trans
        (isotopicThrough_mono le_top hff))
    rw [hφ.unique (hW.isShellMap Z M hN), hx, hy]
    exact hψ f W ⟨f', hff, hW⟩
  · rintro ⟨x, hx, rfl⟩ f W ⟨f', hf, hW⟩
    obtain hN | hN := Nat.eq_zero_or_pos (size d.marks)
    · exact hW.map_strandState Z M hN x.hom
    · exact (x.isInvariant_iff_isShell Z M like).1 hx _
        (ComplementaryLemmas.PointDefects.isShell_iff.2 ⟨f, rfl⟩) _
        ⟨f, f', rfl, hf, hW.isShellMap Z M hN⟩

end DefectTQFT.RTDefect

end
