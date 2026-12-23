/-
The flattened class of an idealization as a value on the fundamental chain.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Value
import Canon.Lemmas.ExtendedBloch.Decorated.GluingFlattening
import Canon.Lemmas.ExtendedBloch.Decorated.StrongDecoration

/-!
# The flattened class as a value

An idealization of a continuous map to the cusp compactification gives vectors over the points at
infinity of the vertices of the lifts, agreeing across glued sides.
Strong flattenings of its shapes are then decorations of the lifts, so their class in the extended
pre-Bloch group is the value of one linear map on the chain of the lifts and lies in the extended
Bloch group. The principal decorations show that there are strong flattenings.

## Main results

* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_refined_value`
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_flattenings`
-/

noncomputable section

open Set Matrix Topology CuspChains Finsupp SingularSubdivision DecoratedSimplex StrongFlattening
  RogersSheets
open scoped MatrixGroups OnePoint

namespace FlattenedBloch

/-- The symbol of a flattening, zero at the numbers `0` and `1`. -/
def symbolOrZero (z : ℂ) (p q : ℤ) : PreBlochGroup :=
  if h : z ≠ 0 ∧ z ≠ 1 then PreBlochGroup.symbol ⟨⟨z, h⟩, p, q⟩ else 0

/-- It is the symbol at a flattening. -/
theorem symbolOrZero_flattening (F : Flattening) :
    symbolOrZero F.z.1 F.p F.q = PreBlochGroup.symbol F := by
  rw [symbolOrZero, dif_pos F.z.2]

/-- It kills the lifted five-term relations. -/
theorem symbolOrZero_fiveTerm (x : Fin 5 → ℂ) (p q : Fin 5 → ℤ) (h : IsFiveTerm x p q) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • symbolOrZero (x i) (p i) (q i) = 0 := by
  obtain ⟨⟨a, b, ha₀, ha₁, hb₀, hb₁, hab, hx⟩, heq⟩ := h
  have hz : ∀ i, x i ≠ 0 ∧ x i ≠ 1 := fun i => by
    rw [hx]
    have ha' : 1 - a⁻¹ ≠ 0 := sub_ne_zero.2 fun e => ha₁ (inv_eq_one.1 e.symm)
    have hb' : 1 - b⁻¹ ≠ 0 := sub_ne_zero.2 fun e => hb₁ (inv_eq_one.1 e.symm)
    have ha'' : (1 : ℂ) - a ≠ 0 := sub_ne_zero.2 ha₁.symm
    have hb'' : (1 : ℂ) - b ≠ 0 := sub_ne_zero.2 hb₁.symm
    fin_cases i <;>
      simp [ha₀, ha₁, hb₀, hb₁, ha', hb', ha'', hb'', div_eq_one_iff_eq, hab, hab.symm]
  let F : Fin 5 → Flattening := fun i => ⟨⟨x i, hz i⟩, p i, q i⟩
  have hF : IsLiftedFiveTerm F := ⟨⟨a, b, ha₀, ha₁, hb₀, hb₁, hab, hx⟩, heq⟩
  rw [Finset.sum_congr rfl fun (i : Fin 5) _ => congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
    (show symbolOrZero (x i) (p i) (q i) = _ from symbolOrZero_flattening (F i))]
  simp only [PreBlochGroup.symbol, ← map_zsmul, ← map_sum]
  refine (QuotientAddGroup.eq_zero_iff _).2 ?_
  have hmem : ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (F i) 1 ∈ fiveTermRelations :=
    AddSubgroup.subset_closure (by first | exact ⟨F, hF, rfl⟩ | exact Or.inl ⟨F, hF, rfl⟩)
  first
    | exact hmem
    | exact AddSubgroup.mem_sup_left hmem

/-- The wedge of two numbers. -/
def numberWedge : ℂ →+ ℂ →+ ⋀[ℤ]^2 ℂ :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => exteriorPower.ιMulti ℤ 2 ![a, b])
    fun b c => by
      have e : ∀ x, Function.update ![a, (0 : ℂ)] 1 x = ![a, x] := fun x => by
        ext i; fin_cases i <;> simp
      simpa only [e] using (exteriorPower.ιMulti ℤ 2).map_update_add ![a, (0 : ℂ)] 1 b c)
    fun a a' => by
      ext b : 1
      have e : ∀ x, Function.update ![(0 : ℂ), b] 0 x = ![x, b] := fun x => by
        ext i; fin_cases i <;> simp
      simpa only [e, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply] using
        (exteriorPower.ιMulti ℤ 2).map_update_add ![(0 : ℂ), b] 0 a a'

/-- The wedge is alternating. -/
theorem numberWedge_self (a : ℂ) : numberWedge a a = 0 :=
  (exteriorPower.ιMulti ℤ 2).map_eq_zero_of_eq ![a, a] (i := 0) (j := 1) rfl (by decide)

end FlattenedBloch

namespace DecoratedSimplex

/-- The signed sum of the wedges of the log parameters of paired decorated tetrahedra vanishes. -/
theorem sum_wedge_eq_zero {A : Type*} [AddCommGroup A] (w : ℂ →+ ℂ →+ A) (hw : ∀ x, w x x = 0)
    {ι : Type*} [Fintype ι] (D : ι → Simplex 4) (ε : ι → ℤ) (pair : ι × Fin 4 → ι × Fin 4)
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (hglue : ∀ f, ∃ B : SL(2, ℂ), B • (D f.1).face f.2 = (D (pair f).1).face (pair f).2) :
    ∑ j, ε j • w (D j).w0 (D j).w1 = 0 := by
  simp only [wedge_w0_w1 w hw, Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type' (f := fun j (i : Fin 4) =>
    (ε j * (-1) ^ (i : ℕ)) • triangleWedge w ((D j).face i))]
  refine Finset.sum_involution (fun f _ => pair f) (fun f _ => ?_) (fun f _ hne he => hne ?_)
    (fun _ _ => Finset.mem_univ _) fun f _ => hpair f
  · obtain ⟨B, hB⟩ := hglue f
    rw [hsign f, ← hB, triangleWedge_smul, neg_smul, add_neg_cancel]
  · have := hsign f
    rw [he] at this
    rw [show ε f.1 * (-1) ^ (f.2 : ℕ) = 0 by omega, zero_smul]

end DecoratedSimplex

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {K : OrderedGluing}
  {φ : K.Space → CuspCompactification S.Γ}

namespace IsCuspCoordinates

variable {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **Vectors at the vertices of the lifts**, over their points at infinity, agreeing across
glued sides. -/
theorem exists_vertexVectors (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (v : S.Cusp → SignedVec)
    (hv : letI := cuspAction hΓ; ∀ (γ : S.Γ) p, v (γ • p) = (lift hΓ).toFun γ • v p)
    (hvp : ∀ p, (v p).point = p.1) (hφ : Continuous φ) (D : IdealizationData S.Γ K φ) :
    letI := cuspAction hΓ
    ∃ V : Fin K.numTet → Fin 4 → SignedVec,
      (∀ t e, (V t e).point = D.point t e) ∧
      (∀ t e p, h.hatLift hΓ hφ D t (stdSimplex.vertex e) = (h.ballSystem hΓ).ideal p →
        V t e = v p) ∧
      (∀ t e e', e ≠ e' → areaSq (V t e) (V t e') ≠ 0) ∧
      ∀ (f : Fin K.numTet × Fin 4) (γ : S.Γ),
        γ • (h.hatLift hΓ hφ D f.1).comp (SingularSubdivision.face 2 f.2) =
          (h.hatLift hΓ hφ D (K.partner f).1).comp
            (SingularSubdivision.face 2 (K.partner f).2) →
        ∀ n : Fin 3, (lift hΓ).toFun γ • V f.1 (f.2.succAbove n) =
          V (K.partner f).1 ((K.partner f).2.succAbove n) := by
  let _ := cuspAction hΓ
  let _ : MulAction S.Γ SignedVec := (lift hΓ).compAction neg_one_smul_signedVec
  obtain ⟨ψ₀, hψ₀, hψp⟩ := D.exists_vertexMap hΓ (h.closedLift_eq hΓ hφ D)
    (h.point_eq_of_closedLift_eq hΓ hφ D)
  let ψ : K.Space → (h.ballSystem hΓ).Hat → OnePoint ℂ := fun w x =>
    CuspidalHalfSpace.idealPoint (ψ₀ w) (h.hatHomeomorph hΓ x)
  have hψ : ∀ w (γ : S.Γ) x, ψ w (γ • x) = moebiusAtInfinity ((lift hΓ).toFun γ) (ψ w x) :=
    fun w γ x => by
      rcases x with x | p
      · show ψ₀ w (γ • x) = _
        rw [← moebius_lift_apply hΓ, hψ₀ _ (moebius_lift_mem hΓ γ)]
        rfl
      · rfl
  have hfree : ∀ (γ : S.Γ) (x : UpperHalfSpace), γ • x = x → γ = 1 := fun γ x hx =>
    Subtype.ext (S.free γ.1 γ.2 x hx)
  choose u hu hux using fun w => EquivariantChain.exists_equivariant_section (G := S.Γ)
    (fun (x : (h.ballSystem hΓ).Hat) (y : SignedVec) =>
      y.point = ψ w x ∧ ∀ p, x = (h.ballSystem hΓ).ideal p → y = v p)
    (fun γ x y hy => ⟨by
      show ((lift hΓ).toFun γ • y).point = _
      rw [← moebiusAtInfinity_point, hy.1, hψ], fun p hp => by
      rw [hy.2 (γ⁻¹ • p) ((eq_inv_smul_iff.2 hp).trans rfl)]
      exact (hv γ (γ⁻¹ • p)).symm.trans (congrArg v (smul_inv_smul γ p))⟩)
    (fun x => by
      rcases x with y | p
      · exact ⟨.mk (PreBloch.coord (ψ w ((h.ballSystem hΓ).incl y))) (coord_ne_zero _),
          ⟨(SignedVec.point_mk _ _).trans (pointOf_coord _),
            fun q hq => (Sum.inl_ne_inr hq).elim⟩,
          fun γ hγ => by rw [hfree γ y (Sum.inl_injective hγ), one_smul]⟩
      · exact ⟨v p, ⟨hvp p, fun q hq => congrArg v (Sum.inr_injective hq)⟩,
          fun γ hγ => (hv γ p).symm.trans (congrArg v (Sum.inr_injective hγ))⟩)
  let pt : Fin K.numTet → Fin 4 → K.Space := fun t e => K.toSpace t (stdSimplex.vertex e)
  have hp (t : Fin K.numTet) (e : Fin 4) :
      (u (pt t e) (h.hatLift hΓ hφ D t (stdSimplex.vertex e))).point = D.point t e :=
    ((hux _ _).1.trans (congrArg (CuspidalHalfSpace.idealPoint _)
      ((h.hatHomeomorph hΓ).apply_symm_apply _))).trans (hψp t e)
  refine ⟨fun t e => u (pt t e) (h.hatLift hΓ hφ D t (stdSimplex.vertex e)), hp,
    fun t e p hp => (hux _ _).2 p hp, fun t e e' he => SignedVec.areaSq_ne_zero ?_,
    fun f γ hγ n => ?_⟩
  · rw [hp, hp]
    exact (D.distinct t).ne he
  · have hpt : pt f.1 (f.2.succAbove n) = pt (K.partner f).1 ((K.partner f).2.succAbove n) := by
      refine Quot.sound ⟨f.2, ?_, rfl, fun c => ?_⟩
      · show (stdSimplex.vertex (f.2.succAbove n) : Fin 4 → ℝ) f.2 = 0
        rw [stdSimplex.vertex_coe, Pi.single_eq_of_ne (Fin.succAbove_ne f.2 n).symm]
      · show (stdSimplex.vertex ((K.partner f).2.succAbove n) : Fin 4 → ℝ)
            ((K.partner f).2.succAbove c) =
          (stdSimplex.vertex (f.2.succAbove n) : Fin 4 → ℝ) (f.2.succAbove c)
        simp [stdSimplex.vertex_coe, Pi.single_apply, Fin.succAbove_right_injective.eq_iff]
    have e := DFunLike.congr_fun hγ (stdSimplex.vertex n)
    simp only [ContinuousMap.smul_apply, ContinuousMap.comp_apply, SingularSubdivision.face,
      ContinuousMap.coe_mk, stdSimplex.map_vertex] at e
    show (lift hΓ).toFun γ • u (pt f.1 _) _ = u (pt (K.partner f).1 _) _
    rw [← hpt]
    exact ((hu _ γ _).symm.trans (congrArg (u _) e) :)

/-- The vectors give the shapes. -/
theorem ratio_vertexVectors (D : IdealizationData S.Γ K φ) {V : Fin K.numTet → Fin 4 → SignedVec}
    (hV : ∀ t e, (V t e).point = D.point t e)
    (hne : ∀ t e e', e ≠ e' → areaSq (V t e) (V t e') ≠ 0) (t : Fin K.numTet) :
    (D.shape t).1 =
      CrossRatioCocycle.ratio (V t 0).rep (V t 1).rep (V t 2).rep (V t 3).rep := by
  have e := (DecoratedSimplex.Simplex.ofVertices (V t) (hne t)).shape_eq_crossRatio
  simp only [DecoratedSimplex.Simplex.shape, DecoratedSimplex.Simplex.ofVertices] at e
  rw [e]
  show _ = PreBloch.crossRatio (V t 0).point (V t 1).point (V t 2).point (V t 3).point
  rw [hV, hV, hV, hV]
  rfl

/-- **The flattened class is a value on the chain of the lifts.** One linear map, killing the
chains in the ends and the boundaries, gives the class of every strong flattening of the shapes
of an idealization of a continuous map, and this class lies in the extended Bloch group. -/
theorem exists_refined_value (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := cuspAction hΓ
    ∃ W : SChain X 3 →ₗ[ℤ] FlattenedBloch.PreBlochGroup,
      (∀ e : SChain X 3, (∀ τ ∈ e.support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
        W e = 0) ∧
      (∀ c : SChain X 4, W (sbdry X 3 c) = 0) ∧
      ∀ (K : OrderedGluing) (φ : K.Space → CuspCompactification S.Γ) (hφ : Continuous φ)
        (D : IdealizationData S.Γ K φ) (ε : Fin K.numTet → ℤ), K.IsOrientation ε →
        ∀ F : Fin K.numTet → FlattenedBloch.Flattening, (∀ t, (F t).z = D.shape t) →
          FlattenedBloch.IsStrongFlattening K ε F →
        FlattenedBloch.flatteningClass ε F = W ((h.ballSystem hΓ).project (projMap S) 3
            ((h.ballSystem hΓ).toRelative 3
              (∑ t, single (h.hatLift hΓ hφ D t) (ε t)))) ∧
          FlattenedBloch.flatteningClass ε F ∈ FlattenedBloch.blochGroup ∧
          mapDomain (Quotient.mk'' : C(Splx 2, (h.ballSystem hΓ).Hat) →
              MulAction.orbitRel.Quotient S.Γ C(Splx 2, (h.ballSystem hΓ).Hat))
            (sbdry (h.ballSystem hΓ).Hat 2
              (∑ t, single (h.hatLift hΓ hφ D t) (ε t))) = 0 := by
  let _ := cuspAction hΓ
  obtain ⟨v, hv, hvp⟩ := h.exists_vectors hΓ
  obtain ⟨W, hWe, hWb, hW⟩ := (h.ballSystem hΓ).exists_cycle_value (projMap S)
    (fun γ x hx => Subtype.ext (S.free γ.1 γ.2 x hx)) S.proj_isCoveringMap S.proj_surj
    (fun x y => S.proj_eq_iff_exists_mem.trans
      ⟨fun ⟨γ, hγ, e⟩ => ⟨⟨γ, hγ⟩, e⟩, fun ⟨γ, e⟩ => ⟨γ.1, γ.2, e⟩⟩)
    (lift hΓ) v hv FlattenedBloch.symbolOrZero FlattenedBloch.symbolOrZero_fiveTerm
  refine ⟨W, hWe, hWb, fun K φ hφ D ε hε F hF hstr => ?_⟩
  obtain ⟨V, hVp, hVc, hne, hVg⟩ := h.exists_vertexVectors hΓ v hv hvp hφ D
  let G : Fin K.numTet → Fin 4 → Fin K.numTet → Fin 4 → SL(2, ℂ) → Prop := fun j i j' i' B =>
    K.partner (j, i) = (j', i') ∧ ∀ n : Fin 3, B • V j (i.succAbove n) = V j' (i'.succAbove n)
  obtain ⟨c, s, hs, hc, hg⟩ :=
    StrongFlattening.exists_potentials_of_isStrongFlattening hε hstr
  obtain ⟨σ, hσv, hσ, hσf⟩ := StrongFlattening.exists_decoration G hne
    (fun j i j' i' B hB => hB.2) (fun t => (F t).z.1)
    (fun t => by rw [hF]; exact ratio_vertexVectors D hVp hne t)
    (fun t => (F t).p) (fun t => (F t).q) c s hs
    (fun j i j' i' B hB n => by simpa only [hB.1] using hc (j, i) n)
    (fun j i j' i' B hB => by simpa only [hB.1] using hg (j, i))
  have hcell : ∀ t, (h.ballSystem hΓ).IsCell v (h.hatLift hΓ hφ D t) (σ t) := fun t =>
    ⟨fun x ⟨e, e', hee, he, he'⟩ => ⟨_, congrArg (h.hatHomeomorph hΓ).symm
      (h.closedLift_eq hΓ hφ D t x (stdSimplex.ne_vertex_of_ne_zero hee he he')).symm⟩,
      fun e p hp => by rw [hσv]; exact hVc t e p hp⟩
  have hglue : ∀ f, ∃ γ : S.Γ,
      γ • (h.hatLift hΓ hφ D f.1).comp (SingularSubdivision.face 2 f.2) =
        (h.hatLift hΓ hφ D (K.partner f).1).comp
          (SingularSubdivision.face 2 (K.partner f).2) ∧
      (lift hΓ).toFun γ • (σ f.1).face f.2 = (σ (K.partner f).1).face (K.partner f).2 := fun f => by
    obtain ⟨γ, hγ, -⟩ := h.exists_smul_face_eq hΓ hφ D f
    exact ⟨γ, hγ, (hσf _ _ _ _ _ ⟨rfl, hVg f γ hγ⟩).symm⟩
  obtain ⟨hval, hcyc⟩ := hW (Fin K.numTet) _ σ ε K.partner hcell K.partner_partner hε.2 hglue
  have hsym : ∀ t, FlattenedBloch.symbolOrZero (σ t).shape (σ t).flatP (σ t).flatQ =
      FlattenedBloch.PreBlochGroup.symbol (F t) := fun t => by
    rw [(hσ t).1, (hσ t).2.1, (hσ t).2.2, FlattenedBloch.symbolOrZero_flattening]
  simp only [hsym] at hval
  refine ⟨hval, ?_, hcyc⟩
  show FlattenedBloch.nu _ = 0
  simp only [FlattenedBloch.flatteningClass, map_sum, map_zsmul]
  rw [← sum_wedge_eq_zero FlattenedBloch.numberWedge FlattenedBloch.numberWedge_self σ ε
    K.partner K.partner_partner hε.2 fun f => (hglue f).elim fun γ hγ => ⟨_, hγ.2⟩]
  refine Finset.sum_congr rfl fun t _ => congrArg (ε t • ·) ?_
  rw [← Simplex.flatFst_flatP, ← Simplex.flatSnd_flatQ, (hσ t).1, (hσ t).2.1, (hσ t).2.2]
  show FlattenedBloch.nu (QuotientAddGroup.mk' _ (Finsupp.single (F t) 1)) = _
  simp [FlattenedBloch.nu, FlattenedBloch.numberWedge, FlattenedBloch.Flattening.logParam,
    flatFst, flatSnd]

/-- **There are strong flattenings** of the shapes of every idealization of a continuous map: those
of the principal decorations. -/
theorem exists_flattenings (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hφ : Continuous φ) (D : IdealizationData S.Γ K φ) {ε : Fin K.numTet → ℤ}
    (hε : K.IsOrientation ε) :
    ∃ F : Fin K.numTet → FlattenedBloch.Flattening, (∀ t, (F t).z = D.shape t) ∧
      FlattenedBloch.IsStrongFlattening K ε F := by
  let _ := cuspAction hΓ
  obtain ⟨v, hv, hvp⟩ := h.exists_vectors hΓ
  obtain ⟨V, hVp, -, hne, hVg⟩ := h.exists_vertexVectors hΓ v hv hvp hφ D
  let G : Fin K.numTet → Fin 4 → Fin K.numTet → Fin 4 → SL(2, ℂ) → Prop := fun j i j' i' B =>
    K.partner (j, i) = (j', i') ∧ ∀ n : Fin 3, B • V j (i.succAbove n) = V j' (i'.succAbove n)
  obtain ⟨p, q, c, s, hs, hc, hg⟩ := StrongFlattening.exists_flattening G hne
    (fun j i j' i' B hB => hB.2) (fun t => (D.shape t).1)
    (fun t => ratio_vertexVectors D hVp hne t)
  refine ⟨fun t => ⟨D.shape t, p t, q t⟩, fun _ => rfl,
    StrongFlattening.isStrongFlattening_of_potentials hε c s hs (fun f n => ?_) fun f => ?_⟩
  all_goals
    obtain ⟨γ, hγ, -⟩ := h.exists_smul_face_eq hΓ hφ D f
    first
      | exact hc _ _ _ _ _ ⟨rfl, hVg f γ hγ⟩ n
      | exact hg _ _ _ _ _ ⟨rfl, hVg f γ hγ⟩

end IsCuspCoordinates

end CompleteStructure

end Hyperbolic

end
