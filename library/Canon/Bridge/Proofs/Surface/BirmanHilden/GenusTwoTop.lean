/-
Symmetric representatives of the mapping classes of a surface of genus two.
-/
import Canon.Bridge.Proofs.Surface.BirmanHilden.GenusTwo
import Canon.Bridge.Proofs.Surface.BirmanHilden.Quotient
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Orientation
import Canon.Bridge.Proofs.Surface.HomotopicClasses
import Canon.Lemmas.Surface.BirmanHilden.Deck
import Canon.Surface.HyperellipticHomeomorph

/-!
# Symmetric representatives in genus two

There is one double covering of the sphere branched at six points, so a hyperelliptic involution of
a surface of genus two is conjugate to the half turn of the standard surface.  Every homeomorphism
of that surface is homotopic to one commuting with the half turn, so every mapping class has a
representative commuting with the involution.

## Main results

* `Surface.BirmanHilden.exists_homeomorph_intertwining`: involutions with orbit maps branched over
  the marked points are conjugate.
* `Surface.BirmanHilden.exists_commute_of_genus_two`: the symmetric representatives.
-/

open OnePoint Set Function
open scoped Manifold

noncomputable section

namespace Surface.BirmanHilden

/-- Involutions whose orbit maps are double coverings branched at the marked points are
conjugate. -/
theorem exists_homeomorph_intertwining {n : ℕ} (hn : 1 ≤ n) {S T : Type*} [TopologicalSpace S]
    [TopologicalSpace T] [LocallyPathConnectedSpace S] [LocallyPathConnectedSpace T]
    {q : S → OnePoint ℂ} {q' : T → OnePoint ℂ} {ι : S → S} {ι' : T → T}
    (hq : IsBranchedOver n q) (hfib : ∀ x y, q x = q y ↔ y = x ∨ y = ι x)
    (hq' : IsBranchedOver n q') (hfib' : ∀ x y, q' x = q' y ↔ y = x ∨ y = ι' x) :
    ∃ φ : S ≃ₜ T, ∀ x, φ (ι x) = ι' (φ x) := by
  obtain ⟨a, -, -, ha, -⟩ := exists_fiber hq
  obtain ⟨a', -, -, ha', -⟩ := exists_fiber hq'
  obtain ⟨Φ, hΦ, -⟩ := exists_homeomorph_over (M := S × ℝ) (M' := T × ℝ) hn
    (p := Prod.map q id) (p' := Prod.map q' id) hq hq' (a := (a, 0)) (a' := (a', 0))
    (by simp [ha]) (by simp [ha'])
  have h2 : ∀ y, (Φ y).2 = y.2 := fun y => congrArg Prod.snd (hΦ y)
  have h2' : ∀ y, (Φ.symm y).2 = y.2 := fun y => by
    conv_rhs => rw [← Φ.apply_symm_apply y]
    rw [h2]
  let φ : S ≃ₜ T :=
    { toFun := fun x => (Φ (x, 0)).1
      invFun := fun x => (Φ.symm (x, 0)).1
      left_inv := fun x => by
        show (Φ.symm ((Φ (x, 0)).1, 0)).1 = x
        rw [show ((Φ (x, 0)).1, (0 : ℝ)) = Φ (x, 0) from Prod.ext rfl (h2 (x, 0)).symm,
          Φ.symm_apply_apply]
      right_inv := fun x => by
        show (Φ ((Φ.symm (x, 0)).1, 0)).1 = x
        rw [show ((Φ.symm (x, 0)).1, (0 : ℝ)) = Φ.symm (x, 0) from Prod.ext rfl (h2' (x, 0)).symm,
          Φ.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hφ : ∀ x, q' (φ x) = q x := fun x => congrArg Prod.fst (hΦ (x, 0))
  refine ⟨φ, fun x => ?_⟩
  have h : q' (φ x) = q' (φ (ι x)) := by rw [hφ, hφ, hfib]; exact Or.inr rfl
  refine ((hfib' _ _).1 h).elim (fun h1 => ?_) id
  have hx : ι x = x := φ.injective h1
  have h3 : q x = q (φ.symm (ι' (φ x))) := by
    rw [← hφ, ← hφ (φ.symm _), φ.apply_symm_apply, hfib']
    exact Or.inr rfl
  have h4 : φ.symm (ι' (φ x)) = x := ((hfib _ _).1 h3).elim id (fun h => h.trans hx)
  rw [h1]
  exact (φ.symm_apply_eq.1 h4).symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ((⊤ : ℕ∞) : WithTop ℕ∞) S]

/-- Conjugates of maps that preserve an orientation preserve the transported orientation. -/
private theorem homeomorphPreserves_trans_trans {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) 1 M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) 1 N]
    {o : Manifold.Orientation (𝓡 2) M} {u : Manifold.Orientation (𝓡 2) N} {φ : M ≃ₜ N}
    {f : M ≃ₜ M} (hφ : o.HomeomorphPreserves u φ) (hf : o.HomeomorphPreserves o f) :
    u.HomeomorphPreserves u (φ.symm.trans (f.trans φ)) :=
  have h : ∀ {P : Type _} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) P]
      (y : P), (𝓡 2).IsInteriorPoint y := fun _ => BoundarylessManifold.isInteriorPoint
  (hφ.symm_of_isInteriorPoint fun _ _ => h _).trans_of_isInteriorPoint
    (hf.trans_of_isInteriorPoint hφ fun _ _ => h _) fun _ _ => h _

/-- In genus two every mapping class has a representative that commutes with a hyperelliptic
involution. -/
theorem exists_commute_of_genus_two (Sg : ClosedOriented S 2)
    {ι : homeoGroup Sg.orientation (∅ : Set S)}
    (hι : IsHyperellipticHomeomorph Sg.orientation 2 ι)
    (c : HomeoMod Sg.orientation (∅ : Set S)) :
    ∃ φ : homeoGroup Sg.orientation (∅ : Set S), Commute φ ι ∧ QuotientGroup.mk φ = c := by
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  -- the standard surface and its half turn
  obtain ⟨T, Ψ, -, hT⟩ := Sg.exists_model_other
  obtain ⟨e, -⟩ := Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType T hT
  let M := Canon.HandlebodyProfile.Surface 2
  let θ : S ≃ₜ M := Ψ.toHomeomorph.trans e.toHomeomorph
  let o₀ : Manifold.Orientation (𝓡 2) M :=
    Manifold.Orientation.ofOther (Canon.StandardCollar.orientation 2)
  let M₀ : ClosedOriented M 2 := ⟨o₀, Sg.isOfType.of_homeomorph θ⟩
  have hmem : Canon.StandardSurface.halfTurn 2 ∈ homeoGroup o₀ (∅ : Set M) :=
    mem_homeoGroup_empty (Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => Canon.StandardSurface.contMDiff_halfTurn.mdifferentiableAt (by simp))
      fun x _ => (o₀.preserves_toOther_iff o₀ _).1
        (Canon.StandardSurface.isOrientationPreserving_halfTurn o₀.toOther) x)
  obtain ⟨-, -, hcard⟩ :=
    Canon.StandardSurface.isHyperellipticDiffeomorphism_halfTurn (g := 2) o₀.toOther
  have hιM : IsHyperellipticHomeomorph M₀.orientation 2 ⟨_, hmem⟩ :=
    ⟨(Canon.StandardSurface.halfTurn 2).left_inv, hcard, M₀.isOfType⟩
  obtain ⟨q, hq, hfib⟩ := exists_isBranchedOver Sg hι
  obtain ⟨q', hq', hfib'⟩ := exists_isBranchedOver M₀ hιM
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have : ConnectedSpace M := M₀.isOfType.connectedSpace
  obtain ⟨φ, hφ⟩ := exists_homeomorph_intertwining (by norm_num) hq hfib hq' hfib'
  have hφ' : ∀ y, φ.symm (Canon.StandardSurface.halfTurn 2 y) = (ι : S ≃ₜ S) (φ.symm y) :=
    fun y => φ.injective (by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply])
  -- the orientation that the conjugation preserves
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation (𝓡 2) M, Sg.orientation.HomeomorphPreserves o φ :=
    (Sg.orientation.homeomorphPreserves_or_neg o₀ φ).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨k, hk, hom⟩ := Canon.StandardSurface.exists_commute_homotopic o
    (h := φ.symm.trans ((f : S ≃ₜ S).trans φ)) (homeomorphPreserves_trans_trans ho f.2.1)
  have hk' : o.HomeomorphPreserves o k :=
    Manifold.Orientation.homeomorphPreserves_of_homotopic
      (homeomorphPreserves_trans_trans ho f.2.1) hom
  refine ⟨⟨φ.trans (k.trans φ.symm), mem_homeoGroup_empty
      (homeomorphPreserves_trans_trans
        (ho.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint) hk')⟩,
    Subtype.ext (Homeomorph.ext fun x => ?_), ?_⟩
  · show φ.symm (k (φ ((ι : S ≃ₜ S) x))) = (ι : S ≃ₜ S) (φ.symm (k (φ x)))
    rw [hφ, hk, hφ']
  · refine (Sg.homeoMod_mk_eq_mk_of_homotopic (by norm_num) ?_).symm
    have h := ((ContinuousMap.Homotopic.refl (φ.symm : C(M, S))).comp hom).comp
      (ContinuousMap.Homotopic.refl (φ : C(S, M)))
    convert h using 1 <;> exact ContinuousMap.ext fun x => by simp

end Surface.BirmanHilden

end
