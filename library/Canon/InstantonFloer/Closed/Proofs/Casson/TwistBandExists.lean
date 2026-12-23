/-
Twist bands exist on every closed surface with standard generators.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.TwistRing
import Canon.Other.Proofs.Lemmas.Manifold.PointPush.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnNielsenBaer
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleAction
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Existence of twist bands

By the theorem of Dehn, Nielsen and Baer, made smooth and pushed to the base point, standard
generators of a closed oriented surface are the images of those of the standard surface.  So they
have a band for the second generator of every handle, and so for every twist curve, the standard
generators being kept by the changes of tuples.

## Main statements

* `FarTopology.InstantonClosed.Casson.exists_diffeomorph_inducing`: isomorphisms of the groups of
  based closed surfaces come from based diffeomorphisms.
* `FarTopology.InstantonClosed.Casson.exists_twistBand`: the bands.
-/

noncomputable section

open Set SU2Rep Canon Canon.CharacterVariety Canon.StandardSurface Canon.HandlebodyProfile
open scoped Manifold ContDiff unitInterval

open Path.Homotopic.Quotient renaming mk → pmk

namespace FarTopology.InstantonClosed.Casson

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The images of a loop under homotopic maps are conjugate by the track of its base point. -/
theorem mk_map_homotopy {f f' : C(X, Y)} (K : f.Homotopy f') {x : X} (a : Path x x) :
    pmk (a.map f'.continuous) =
      (pmk (K.evalAt x)).symm.trans ((pmk (a.map f.continuous)).trans (pmk (K.evalAt x))) := by
  have h := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt K a)
  simp only [Path.Homotopic.Quotient.mk_trans] at h
  rw [h, ← Path.Homotopic.Quotient.trans_assoc]
  simp

/-- Conjugating by a path and back cancels it. -/
theorem mk_conj_cancel {a b c : X} (s : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient a c) (r : Path.Homotopic.Quotient a a) :
    (q.symm.trans s).trans ((s.symm.trans (r.trans s)).trans (s.symm.trans q)) =
      q.symm.trans (r.trans q) := by
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc s s.symm]
  simp only [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  rw [← Path.Homotopic.Quotient.trans_assoc s s.symm]
  simp

/-- Topological isotopies are homotopies. -/
theorem exists_homotopy_of_areIsotopic {f f' : X ≃ₜ Y} (h : AreIsotopic f f') :
    Nonempty ((f : C(X, Y)).Homotopy (f' : C(X, Y))) := by
  obtain ⟨F, -, h0, h1⟩ := h
  exact ⟨{ toFun := fun z => (F z).2
           continuous_toFun := continuous_snd.comp F.continuous
           map_zero_left := fun x => congrArg Prod.snd (h0 x)
           map_one_left := fun x => congrArg Prod.snd (h1 x) }⟩

end

section

variable {F S : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- An isomorphism of the groups of based closed oriented surfaces of positive genus is induced by
a diffeomorphism carrying the base point to the base point. -/
theorem exists_diffeomorph_inducing (oF : ManifoldOrientation (𝓡 2) F)
    (oS : ManifoldOrientation (𝓡 2) S) {x : F} {y : S} [Nontrivial (FundamentalGroup F x)]
    (ψ : FundamentalGroup F x ≃* FundamentalGroup S y) :
    ∃ (Φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (h : Φ x = y), ∀ a,
      FundamentalGroup.mapOfEq ⟨Φ, Φ.continuous⟩ h a = ψ a := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨b, q, hb⟩ := exists_homeomorph_inducing
    ⟨‹_›, ‹_›, ‹_›, manifoldInterior_eq_univ_of_chartedSpace⟩
    ⟨‹_›, ‹_›, ‹_›, manifoldInterior_eq_univ_of_chartedSpace⟩
    (isOrientableManifold_of_manifoldOrientation oF)
    (isOrientableManifold_of_manifoldOrientation oS) ψ
  obtain ⟨Φ₀, hiso⟩ := exists_diffeomorph_areIsotopic b
  obtain ⟨K⟩ := exists_homotopy_of_areIsotopic hiso
  let t : Path (b x) (Φ₀ x) := K.evalAt x
  obtain ⟨Q, hQ, hQ0, -, w, hw, hwp⟩ := PointPush.isCarried (E := EuclideanSpace ℝ (Fin 2))
    (t.symm.trans q)
  have hy : (Φ₀.trans (Q 1)) x = y := by
    simpa using (hw 1).symm.trans w.target
  refine ⟨Φ₀.trans (Q 1), hy, fun a => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p : Path x x, FundamentalGroup.fromPath (pmk p) = a :=
    Quotient.inductionOn a fun p => ⟨p, rfl⟩
  let K' : (ContinuousMap.id S).Homotopy (⟨Q 1, (Q 1).continuous⟩ : C(S, S)) :=
    { toFun := fun z => Q z.1 z.2
      continuous_toFun := hQ.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := hQ0
      map_one_left := fun _ => rfl }
  have e : pmk w = (pmk t).symm.trans (pmk q) := Path.Homotopic.Quotient.eq.2 hwp
  let W : Path (Φ₀ x) y := (K'.evalAt (Φ₀ x)).cast rfl hy.symm
  have hK' : pmk W = pmk w := congrArg (fun p => pmk p) (Path.ext (funext fun t => (hw t).symm))
  have h1 := mk_map_homotopy K p
  have h2 := mk_map_homotopy K' (p.map Φ₀.continuous)
  have hb' : (pmk q).symm.trans ((pmk (p.map b.continuous)).trans (pmk q)) =
      ψ (FundamentalGroup.fromPath (pmk p)) := hb (FundamentalGroup.fromPath (pmk p))
  rw [← hb', FundamentalGroup.mapOfEq_apply]
  change (pmk ((p.map Φ₀.continuous).map (Q 1).continuous)).cast hy.symm hy.symm = _
  rw [h2, show (p.map Φ₀.continuous).map (map_continuous (ContinuousMap.id S)) =
    p.map Φ₀.continuous from rfl]
  show (pmk W).symm.trans ((pmk (p.map Φ₀.continuous)).trans (pmk W)) = _
  rw [hK', e]
  change ((pmk t).symm.trans (pmk q)).symm.trans
    ((pmk (p.map (Φ₀.toHomeomorph : C(F, S)).continuous)).trans
      ((pmk t).symm.trans (pmk q))) = _
  rw [h1]
  have hsymm : ((pmk t).symm.trans (pmk q)).symm = (pmk q).symm.trans (pmk t) := by
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      Path.trans_symm, Path.symm_symm]
  rw [hsymm]
  exact mk_conj_cancel _ _ _

end

variable {Γ : Type*} [Group Γ] {g : ℕ}

/-- A tuple of standard generators of a surface group. -/
def IsStandardTuple (x : Fin g × Fin 2 → Γ) : Prop :=
  IsStandardSurfaceGenerators (fun i => x (i, 0)) fun i => x (i, 1)

omit [Group Γ] in
/-- The values of the letters are the entries. -/
theorem pairValue_eq (x : Fin g × Fin 2 → Γ) :
    (fun p : Fin g × Fin 2 => ![x (p.1, 0), x (p.1, 1)] p.2) = x := by
  funext ⟨i, j⟩
  fin_cases j <;> rfl

/-- The surface word is the product of all the commutators of the letters. -/
theorem relator_of (g : ℕ) :
    WittenVolume.relator (FreeGroup.of : Fin g × Fin 2 → FreeGroup (Fin g × Fin 2)) g =
      SurfaceWord.orientableWord g := by
  rw [WittenVolume.relator, List.take_of_length_le (by simp)]
  rfl

/-- The homomorphism given by a tuple takes the letters to its entries. -/
theorem lift_comp_of {α H : Type*} [Group H] (f : α → H) :
    FreeGroup.lift f ∘ FreeGroup.of = f :=
  funext fun _ => FreeGroup.lift_apply_of

/-- A change of tuples with an inverse, both natural, that keeps the relator keeps standard
tuples. -/
theorem IsStandardTuple.change {x : Fin g × Fin 2 → Γ} (hx : IsStandardTuple x)
    (T S : (Fin g × Fin 2 → FreeGroup (Fin g × Fin 2)) → Fin g × Fin 2 → FreeGroup (Fin g × Fin 2))
    (x' : Fin g × Fin 2 → Γ) (hx' : FreeGroup.lift x ∘ T FreeGroup.of = x')
    (hTS : FreeGroup.lift (T FreeGroup.of) ∘ S FreeGroup.of = FreeGroup.of)
    (hST : FreeGroup.lift (S FreeGroup.of) ∘ T FreeGroup.of = FreeGroup.of)
    (hT : WittenVolume.relator (T FreeGroup.of) g = SurfaceWord.orientableWord g) :
    IsStandardTuple x' := by
  obtain ⟨hs, hk⟩ := hx
  simp only [pairValue_eq] at hs hk
  set φ : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2) :=
    MonoidHom.toMulEquiv (FreeGroup.lift (T FreeGroup.of)) (FreeGroup.lift (S FreeGroup.of))
      (FreeGroup.ext_hom _ _ fun p => by simpa using congrFun hST p)
      (FreeGroup.ext_hom _ _ fun p => by simpa using congrFun hTS p) with hφ
  have e : FreeGroup.lift x' = (FreeGroup.lift x).comp φ.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun p => by simpa [hφ] using (congrFun hx' p).symm
  have hw : φ (SurfaceWord.orientableWord g) = SurfaceWord.orientableWord g := by
    conv_lhs => rw [SurfaceWord.orientableWord, map_list_prod, List.map_ofFn]
    rw [← hT, WittenVolume.relator, List.take_of_length_le (by simp)]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    simp [hφ, WittenVolume.handle, commutatorElement_def]
  refine ⟨?_, ?_⟩ <;> simp only [pairValue_eq, e]
  · exact hs.comp φ.surjective
  · rw [← MonoidHom.comap_ker, hk, Subgroup.comap_equiv_eq_map_symm']
    rw [Subgroup.map_normalClosure _ φ.symm.toMonoidHom φ.symm.surjective, image_singleton]
    congr
    exact φ.symm_apply_eq.2 hw.symm

/-- Flipping a handle keeps standard tuples. -/
theorem IsStandardTuple.flipHandle {x : Fin g × Fin 2 → Γ} (hx : IsStandardTuple x) (i : Fin g) :
    IsStandardTuple (SU2Rep.flipHandle i x) :=
  hx.change (SU2Rep.flipHandle i) (unflipHandle i) _
    (by rw [map_flipHandle, lift_comp_of])
    (by rw [map_unflipHandle, lift_comp_of,
      unflipHandle_flipHandle])
    (by rw [map_flipHandle, lift_comp_of,
      flipHandle_unflipHandle])
    (by rw [relator_flipHandle, relator_of])

/-- Merging two handles keeps standard tuples. -/
theorem IsStandardTuple.mergeHandles {x : Fin g × Fin 2 → Γ} (hx : IsStandardTuple x) {i j : Fin g}
    (hij : (j : ℕ) = i + 1) : IsStandardTuple (SU2Rep.mergeHandles i j x) :=
  hx.change (SU2Rep.mergeHandles i j) (splitHandles i j) _
    (by rw [map_mergeHandles, lift_comp_of])
    (by rw [map_splitHandles, lift_comp_of,
      splitHandles_mergeHandles (TwistCurve.ne_of_mix hij)])
    (by rw [map_mergeHandles, lift_comp_of,
      mergeHandles_splitHandles (TwistCurve.ne_of_mix hij)])
    (by rw [relator_mergeHandles hij, relator_of])

/-- Standard tuples of two groups correspond under an isomorphism. -/
theorem IsStandardTuple.exists_mulEquiv {Γ' : Type*} [Group Γ'] {x : Fin g × Fin 2 → Γ}
    {y : Fin g × Fin 2 → Γ'} (hx : IsStandardTuple x) (hy : IsStandardTuple y) :
    ∃ ψ : Γ ≃* Γ', ∀ p, ψ (x p) = y p := by
  obtain ⟨hs, hk⟩ := hx
  obtain ⟨hs', hk'⟩ := hy
  simp only [pairValue_eq] at hs hk hs' hk'
  let e := QuotientGroup.quotientKerEquivOfSurjective (FreeGroup.lift x) hs
  let e' := QuotientGroup.quotientKerEquivOfSurjective (FreeGroup.lift y) hs'
  let m := QuotientGroup.quotientMulEquivOfEq (hk.trans hk'.symm)
  refine ⟨e.symm.trans (m.trans e'), fun p => ?_⟩
  have h : e.symm (x p) = (FreeGroup.of p : FreeGroup (Fin g × Fin 2)) :=
    e.symm_apply_eq.2 (FreeGroup.lift_apply_of (f := x) (x := p)).symm
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, h]
  exact FreeGroup.lift_apply_of (f := y) (x := p)

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {x₀ : S}

/-- Standard generators have a band for the second generator of every handle. -/
theorem nonempty_twistBand_second (o : ManifoldOrientation (𝓡 2) S)
    {x : Fin g × Fin 2 → FundamentalGroup S x₀} (hx : IsStandardTuple x) (k : Fin g) :
    Nonempty (TwistBand x₀ x (.second k)) := by
  have hstd : IsStandardTuple ((loops g).standard g) := isStandardSurfaceGenerators_loops g
  obtain ⟨ψ, hψ⟩ := hstd.exists_mulEquiv hx
  have : Nontrivial (FundamentalGroup (Surface g) (base g)) := by
    obtain ⟨Φ, hΦ⟩ := exists_hom_of_commute (g := g) (G := Multiplicative ℤ)
      (fun _ => Multiplicative.ofAdd 1) (fun _ => 1) fun _ => Commute.all _ _
    refine ⟨(loops g).x k, 1, fun h => ?_⟩
    have h1 := (hΦ k).1
    rw [h, map_one] at h1
    exact absurd h1 (by decide)
  obtain ⟨Φ, h, hΦ⟩ := exists_diffeomorph_inducing (StandardCollar.orientation g) o ψ
  obtain ⟨B⟩ := nonempty_twistBand_holeRing k
  obtain ⟨B'⟩ := B.nonempty_map Φ h
  rw [show (fun p => FundamentalGroup.mapOfEq ⟨Φ, Φ.continuous⟩ h ((loops g).standard g p)) = x from
    funext fun p => (hΦ _).trans (hψ p)] at B'
  exact ⟨B'⟩

/-- **Twist bands exist**: standard generators of the group of a closed oriented surface have a
band for every twist curve. -/
theorem exists_twistBand (o : ManifoldOrientation (𝓡 2) S)
    {x : Fin g × Fin 2 → FundamentalGroup S x₀}
    (hx : IsStandardSurfaceGenerators (fun i => x (i, 0)) fun i => x (i, 1)) (T : TwistCurve g) :
    Nonempty (TwistBand x₀ x T) := by
  have hfirst : ∀ {y : Fin g × Fin 2 → FundamentalGroup S x₀}, IsStandardTuple y → ∀ i,
      Nonempty (TwistBand x₀ y (.first i)) := fun hy i =>
    (nonempty_twistBand_second o (hy.flipHandle i) i).elim TwistBand.nonempty_first
  cases T with
  | first i => exact hfirst hx i
  | second i => exact nonempty_twistBand_second o hx i
  | mix i j hij =>
    exact (hfirst (IsStandardTuple.mergeHandles hx hij) j).elim (TwistBand.nonempty_mix hij)

end FarTopology.InstantonClosed.Casson

end
