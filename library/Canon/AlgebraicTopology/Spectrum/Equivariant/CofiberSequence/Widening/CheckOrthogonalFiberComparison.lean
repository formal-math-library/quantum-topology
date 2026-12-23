import Canon.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence
import Canon.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence.LoopInclusion


open CategoryTheory OnePoint unitInterval

noncomputable section

namespace CoordinateFree.GPrespectrum.OrthogonalComparison

open OrthogonalGSpectrum Matrix

variable {G : Type} [Group G] [TopologicalSpace G] {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

theorem forget_homotopyFiber_levels (F : PrespectrumForget 𝒰)
    {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y) :
    ∃ e : ∀ V : 𝒰.indexingSet, (homotopyFiber (F.functor.map f)).space V ≃ₜ
        (homotopyFiberSpectrum f).obj.V.X (Module.finrank ℝ V.1),
      (∀ V, e V ((homotopyFiber (F.functor.map f)).base V) =
        (homotopyFiberSpectrum f).obj.V.base _) ∧
      (∀ V g p, e V ((homotopyFiber (F.functor.map f)).act V g p) =
        (homotopyFiberSpectrum f).diagonalAct (F.ρ V) g (e V p)) ∧
      (∀ (V W : 𝒰.indexingSet) (h : V.1 ≤ W.1) (m : ℕ)
        (hm : Module.finrank ℝ V.1 + m = Module.finrank ℝ W.1)
        (c : OrthonormalBasis (Fin m) ℝ ↥(W.1 ⊓ V.1ᗮ))
        (C : Matrix.orthogonalGroup (Fin (Module.finrank ℝ W.1)) ℝ),
        (∀ (y : Fin (Module.finrank ℝ V.1) → ℝ) (z : Fin m → ℝ),
          ∑ i, ((C : Matrix (Fin _) (Fin _) ℝ) *ᵥ (Fin.append y z ∘ Fin.cast hm.symm)) i •
            (F.b W i : U) = ∑ i, y i • (F.b V i : U) + ∑ j, z j • (c j : U)) → ∀ p a,
        e W ((homotopyFiber (F.functor.map f)).structureMap V W h (p, OnePoint.some a)) =
          (homotopyFiberSpectrum f).obj.V.act _ C ((homotopyFiberSpectrum f).obj.V.σ _ m _ hm
            (e V p) (OnePoint.some fun j => inner ℝ (c j : U) (a : U)))) ∧
      (∀ V p t, (e V p).1.1 t = F.level Y V (p.1.1 t)) ∧
      (∀ V p, (homotopyFiberProj f).hom.hom.f _ (e V p) =
        F.level X V p.1.2) ∧
      ∀ (V : 𝒰.indexingSet) {L : GPrespectrum.{0, 0, 0} 𝒰}
        (Q : L.Pairing (F.functor.obj Y) (∞ : OnePoint ℝ) fun _ s => s) (ω : L.space V)
        (ω' : (loopCotensor Y).obj.obj.V.X (Module.finrank ℝ V.1)),
        (∀ s, ((loopCotensor Y).e _ ω').1 s = F.level Y V (Q.map V (ω, s))) →
        e V ((homotopyFiber.incl (F.functor.map f) Q).toHom.map V ω) =
          (homotopyFiberIncl f (loopCotensor Y)).hom.hom.f _ ω' := by
  have hb : ∀ {Z : OrthogonalGSpectrum.{0} G} (V : 𝒰.indexingSet),
      (F.level Z V).symm (Z.obj.V.base _) = (F.functor.obj Z).base V := fun V =>
    (F.level _ V).symm_apply_eq.2 (F.level_base _ V).symm
  let e : ∀ V : 𝒰.indexingSet, (homotopyFiber (F.functor.map f)).space V ≃ₜ
      (homotopyFiberSpectrum f).obj.V.X (Module.finrank ℝ V.1) := fun V =>
    { toFun := fun p => ⟨((F.level Y V : C(_, _)).comp p.1.1, F.level X V p.1.2),
        by
          change F.level Y V (p.1.1 0) = _
          rw [p.2.1]; exact F.level_base Y V,
        by
          change F.level Y V (p.1.1 1) = _
          rw [p.2.2]; exact F.level_map f V p.1.2⟩
      invFun := fun q => ⟨(((F.level Y V).symm : C(_, _)).comp q.1.1,
          (F.level X V).symm q.1.2),
        by
          change (F.level Y V).symm (q.1.1 0) = _
          rw [q.2.1]; exact hb V,
        by
          change (F.level Y V).symm (q.1.1 1) = _
          refine (F.level Y V).symm_apply_eq.2 ?_
          rw [F.level_map, Homeomorph.apply_symm_apply]
          exact q.2.2⟩
      left_inv := fun p => Subtype.ext <| Prod.ext
        (ContinuousMap.ext fun t => (F.level Y V).symm_apply_apply _)
        ((F.level X V).symm_apply_apply _)
      right_inv := fun q => Subtype.ext <| Prod.ext
        (ContinuousMap.ext fun t => (F.level Y V).apply_symm_apply _)
        ((F.level X V).apply_symm_apply _)
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact (ContinuousMap.continuous_postcomp _).comp continuous_subtype_val.fst
        · exact (F.level X V).continuous.comp continuous_subtype_val.snd
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact (ContinuousMap.continuous_postcomp _).comp continuous_subtype_val.fst
        · exact (F.level X V).symm.continuous.comp continuous_subtype_val.snd }
  refine ⟨e, fun V => ?_, fun V g p => ?_, fun V W h m hm c C hC p a => ?_,
    fun V p t => rfl, fun V p => rfl, fun V L Q ω ω' hω => ?_⟩
  · exact Subtype.ext <| Prod.ext (ContinuousMap.ext fun _ => F.level_base Y V)
      (F.level_base X V)
  · exact Subtype.ext <| Prod.ext (ContinuousMap.ext fun _ => F.level_act Y V g _)
      (F.level_act X V g _)
  · exact Subtype.ext <| Prod.ext
      (ContinuousMap.ext fun _ => F.level_structureMap Y V W h m hm c C hC _ a)
      (F.level_structureMap X V W h m hm c C hC _ a)
  · exact Subtype.ext <| Prod.ext (ContinuousMap.ext fun t => (hω _).symm)
      (F.level_base X V)

theorem forget_connecting (F : PrespectrumForget 𝒰) {X Y : OrthogonalGSpectrum.{0} G}
    (f : X ⟶ Y) (H : Subgroup G) (T : 𝒰.indexingSet) (n : ℕ)
    (φ : homotopyFiber (F.functor.map f) ⟶ F.functor.obj (homotopyFiberSpectrum f))
    (hφ₁ : ∀ V p t, (F.level (homotopyFiberSpectrum f) V (φ.toHom.map V p)).1.1 t =
      F.level Y V (p.1.1 t))
    (hφ₂ : ∀ V p, (F.level (homotopyFiberSpectrum f) V (φ.toHom.map V p)).1.2 =
      F.level X V p.1.2)
    (ψ : (F.functor.obj Y).loop ⟶ F.functor.obj (loopCotensor Y).obj)
    (hψ : ∀ V ω s, ((loopCotensor Y).e _ (F.level (loopCotensor Y).obj V (ψ.toHom.map V ω))).1 s =
      F.level Y V ((loopEval (F.functor.obj Y)).map V (ω, s)))
    (y : (F.functor.obj Y).homotopyGroup H T (n + 1)) :
    StableClasses.map φ (homotopyFiber.connecting H T n (F.functor.map f) y) =
      StableClasses.map (F.functor.map (homotopyFiberIncl f (loopCotensor Y)))
        (StableClasses.map ψ ((Equiv.ofBijective _ (loopMap_bijective (F.functor.obj Y) H T n)).symm y)) := by
  have key : ∀ V ω, φ.toHom.map V ((homotopyFiber.incl (F.functor.map f) (loopEval (F.functor.obj Y))).toHom.map V ω) =
      (F.functor.map (homotopyFiberIncl f (loopCotensor Y))).toHom.map V (ψ.toHom.map V ω) := by
    intro V ω
    refine (F.level (homotopyFiberSpectrum f) V).injective ?_
    rw [F.level_map]
    refine Subtype.ext <| Prod.ext (ContinuousMap.ext fun t => ?_) ?_
    · rw [hφ₁]
      exact (hψ V ω _).symm
    · rw [hφ₂]
      exact F.level_base X V
  show StableClasses.map φ (StableClasses.map (homotopyFiber.incl (F.functor.map f) (loopEval (F.functor.obj Y)))
      ((Equiv.ofBijective _ (loopMap_bijective (F.functor.obj Y) H T n)).symm y)) = _
  generalize (Equiv.ofBijective _ (loopMap_bijective (F.functor.obj Y) H T n)).symm y = z
  induction z using Quot.ind with | mk g => ?_
  show (Quot.mk _ ⟨g.1, (g.2.map (homotopyFiber.incl (F.functor.map f) (loopEval (F.functor.obj Y)))).map φ⟩ :
      (F.functor.obj (homotopyFiberSpectrum f)).homotopyGroup H T n) =
    Quot.mk _ ⟨g.1, (g.2.map ψ).map (F.functor.map (homotopyFiberIncl f (loopCotensor Y)))⟩
  congr 2
  ext x
  exact key _ _

theorem exists_frame (F : PrespectrumForget 𝒰) (V W : 𝒰.indexingSet) (h : V.1 ≤ W.1) :
    ∃ (m : ℕ) (hm : Module.finrank ℝ V.1 + m = Module.finrank ℝ W.1)
      (c : OrthonormalBasis (Fin m) ℝ ↥(W.1 ⊓ V.1ᗮ))
      (C : Matrix.orthogonalGroup (Fin (Module.finrank ℝ W.1)) ℝ),
      ∀ (y : Fin (Module.finrank ℝ V.1) → ℝ) (z : Fin m → ℝ),
        ∑ i, ((C : Matrix (Fin _) (Fin _) ℝ) *ᵥ (Fin.append y z ∘ Fin.cast hm.symm)) i •
          (F.b W i : U) = ∑ i, y i • (F.b V i : U) + ∑ j, z j • (c j : U) := by
  have : FiniteDimensional ℝ W.1 := W.2.1
  have : FiniteDimensional ℝ ↥(W.1 ⊓ V.1ᗮ) := Submodule.finiteDimensional_of_le inf_le_left
  have hm : Module.finrank ℝ V.1 + Module.finrank ℝ ↥(W.1 ⊓ V.1ᗮ) = Module.finrank ℝ W.1 := by
    have := Submodule.finrank_add_inf_finrank_orthogonal h
    rwa [inf_comm] at this
  let c := stdOrthonormalBasis ℝ ↥(W.1 ⊓ V.1ᗮ)
  let d' : Fin (Module.finrank ℝ V.1 + Module.finrank ℝ ↥(W.1 ⊓ V.1ᗮ)) → W.1 :=
    Fin.append (fun i => ⟨(F.b V i : U), h (F.b V i).2⟩) (fun j => ⟨(c j : U), (c j).2.1⟩)
  have hd' : ∀ a b, inner ℝ (d' a) (d' b) = if a = b then (1 : ℝ) else 0 := by
    intro a b
    refine Fin.addCases (fun i => ?_) (fun j => ?_) a <;>
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) b
    · simp only [d', Fin.append_left, Submodule.coe_inner, Fin.castAdd_inj]
      rw [← Submodule.coe_inner]
      exact orthonormal_iff_ite.1 (F.b V).orthonormal i i'
    · simp only [d', Fin.append_left, Fin.append_right, Submodule.coe_inner]
      rw [if_neg (fun e => by have := congrArg Fin.val e; simp at this; omega)]
      exact Submodule.inner_right_of_mem_orthogonal (F.b V i).2 (c j').2.2
    · simp only [d', Fin.append_left, Fin.append_right, Submodule.coe_inner]
      rw [if_neg (fun e => by have := congrArg Fin.val e; simp at this; omega)]
      exact Submodule.inner_left_of_mem_orthogonal (F.b V i').2 (c j).2.2
    · simp only [d', Fin.append_right, Submodule.coe_inner, Fin.natAdd_inj]
      rw [← Submodule.coe_inner]
      exact orthonormal_iff_ite.1 c.orthonormal j j'
  let d : Fin (Module.finrank ℝ W.1) → W.1 := fun k => d' (Fin.cast hm.symm k)
  let Cm : Matrix (Fin (Module.finrank ℝ W.1)) (Fin (Module.finrank ℝ W.1)) ℝ :=
    fun i k => inner ℝ (F.b W i) (d k)
  have hC : Cm ∈ Matrix.orthogonalGroup (Fin (Module.finrank ℝ W.1)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have e : ∑ i, Cmᵀ k i * Cm i l = inner ℝ (d k) (d l) := by
      rw [← (F.b W).sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Cm]
      congr 1
      exact real_inner_comm _ _
    rw [e, hd']
    simp only [Fin.cast_inj]
  refine ⟨_, hm, c, ⟨Cm, hC⟩, fun y z => ?_⟩
  have step : ∀ w : Fin (Module.finrank ℝ W.1) → ℝ,
      ∑ i, (Cm *ᵥ w) i • (F.b W i : U) = ∑ k, w k • (d k : U) := by
    intro w
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [← (F.b W).sum_repr' (d k)]
    rw [Submodule.coe_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, smul_smul, mul_comm (w k)]
  change ∑ i, (Cm *ᵥ (Fin.append y z ∘ Fin.cast hm.symm)) i • (F.b W i : U) = _
  rw [step]
  rw [show ∑ k, (Fin.append y z ∘ Fin.cast hm.symm) k • (d k : U) =
      ∑ a, Fin.append y z a • (d' a : U) from
    Fintype.sum_equiv (finCongr hm.symm) _ _ fun k => rfl]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, d']

theorem forget_connecting_built (F : PrespectrumForget 𝒰) {X Y : OrthogonalGSpectrum.{0} G}
    (f : X ⟶ Y) (H : Subgroup G) (T : 𝒰.indexingSet) (n : ℕ) :
    ∃ (φ : homotopyFiber (F.functor.map f) ⟶ F.functor.obj (homotopyFiberSpectrum f))
      (ψ : (F.functor.obj Y).loop ⟶ F.functor.obj (loopCotensor Y).obj),
      (∀ V p t, (F.level (homotopyFiberSpectrum f) V (φ.toHom.map V p)).1.1 t =
        F.level Y V (p.1.1 t)) ∧
      (∀ V p, (F.level (homotopyFiberSpectrum f) V (φ.toHom.map V p)).1.2 =
        F.level X V p.1.2) ∧
      (∀ V, Function.Bijective (φ.toHom.map V)) ∧
      (∀ V ω s, ((loopCotensor Y).e _ (F.level (loopCotensor Y).obj V (ψ.toHom.map V ω))).1 s =
        F.level Y V ((loopEval (F.functor.obj Y)).map V (ω, s))) ∧
      ∀ y, StableClasses.map φ (homotopyFiber.connecting H T n (F.functor.map f) y) =
        StableClasses.map (F.functor.map (homotopyFiberIncl f (loopCotensor Y)))
          (StableClasses.map ψ ((Equiv.ofBijective _ (loopMap_bijective (F.functor.obj Y) H T n)).symm y)) := by
  obtain ⟨e, he0, heact, hesm, hepath, heproj, -⟩ := forget_homotopyFiber_levels F f
  let φ : homotopyFiber (F.functor.map f) ⟶ F.functor.obj (homotopyFiberSpectrum f) :=
    { toHom :=
        { map := fun V => ⟨fun p => (F.level (homotopyFiberSpectrum f) V).symm (e V p),
            (F.level _ V).symm.continuous.comp (e V).continuous⟩
          map_base := fun V => by
            change (F.level _ V).symm (e V _) = _
            rw [he0]
            exact (F.level _ V).symm_apply_eq.2 (F.level_base _ V).symm
          map_structureMap := fun V W h p => by
            obtain ⟨p, a⟩ := p
            change (F.level _ W).symm (e W _) = _
            refine (F.level _ W).symm_apply_eq.2 ?_
            induction a using OnePoint.rec
            case infty =>
              rw [(homotopyFiber (F.functor.map f)).structureMap_infty V W h p, he0,
                (F.functor.obj (homotopyFiberSpectrum f)).structureMap_infty, F.level_base]
            case coe a =>
              obtain ⟨m, hm, c, C, hC⟩ := exists_frame F V W h
              rw [hesm V W h m hm c C hC p a, F.level_structureMap _ V W h m hm c C hC _ a]
              simp only [ContinuousMap.coe_mk, Homeomorph.apply_symm_apply] }
      map_act := fun V g p => by
        change (F.level _ V).symm (e V _) = _
        refine (F.level _ V).symm_apply_eq.2 ?_
        rw [heact, F.level_act]
        simp only [ContinuousMap.coe_mk, Homeomorph.apply_symm_apply] }
  let loopOf : ∀ V, (F.functor.obj Y).loop.space V → (loopCotensor Y).obj.obj.V.X (Module.finrank ℝ V.1) :=
    fun V ω => ⟨(((F.level Y V : C(_, _)).comp ((loopEval (F.functor.obj Y)).map V)).curry ω :
        C((circleSphere G).right.obj.V, Y.obj.V.X (Module.finrank ℝ V.1))), by
      change F.level Y V ((loopEval (F.functor.obj Y)).map V (ω, ∞)) = _
      rw [(loopEval (F.functor.obj Y)).map_infty]
      exact F.level_base Y V⟩
  have hloop : ∀ V, Continuous (loopOf V) := fun V => by
    refine Continuous.subtype_mk ?_ _
    exact (ContinuousMap.curry _).continuous
  let ψ : (F.functor.obj Y).loop ⟶ F.functor.obj (loopCotensor Y).obj :=
    { toHom :=
        { map := fun V => ⟨fun ω => (F.level (loopCotensor Y).obj V).symm (loopOf V ω),
            (F.level _ V).symm.continuous.comp (hloop V)⟩
          map_base := fun V => by
            refine (F.level _ V).symm_apply_eq.2 ?_
            rw [F.level_base]
            exact Subtype.ext (ContinuousMap.ext fun s =>
              (congrArg (F.level Y V) ((loopEval (F.functor.obj Y)).map_base V s)).trans (F.level_base Y V))
          map_structureMap := fun V W h p => by
            obtain ⟨ω, a⟩ := p
            refine (F.level _ W).symm_apply_eq.2 ?_
            induction a using OnePoint.rec
            case infty =>
              rw [(F.functor.obj (loopCotensor Y).obj).structureMap_infty, F.level_base]
              exact Subtype.ext (ContinuousMap.ext fun s =>
                (congrArg (F.level Y W) ((congrArg (fun z => (loopEval (F.functor.obj Y)).map W (z, s))
                  ((F.functor.obj Y).loop.structureMap_infty V W h ω)).trans ((loopEval (F.functor.obj Y)).map_base W s))).trans
                    (F.level_base Y W))
            case coe a =>
              obtain ⟨m, hm, c, C, hC⟩ := exists_frame F V W h
              rw [F.level_structureMap _ V W h m hm c C hC _ a]
              simp only [ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
              exact Subtype.ext (ContinuousMap.ext fun s =>
                (congrArg (F.level Y W) ((loopEval (F.functor.obj Y)).map_structureMap V W h ω (OnePoint.some a) s)).trans
                  (F.level_structureMap Y V W h m hm c C hC _ a)) }
      map_act := fun V g ω => by
        refine (F.level _ V).symm_apply_eq.2 ?_
        rw [F.level_act]
        simp only [ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
        exact Subtype.ext (ContinuousMap.ext fun s =>
          (congrArg (F.level Y V) ((loopEval (F.functor.obj Y)).map_act V g ω s)).trans (F.level_act Y V g _)) }
  have hφ₁ : ∀ V p t, (F.level (homotopyFiberSpectrum f) V (φ.toHom.map V p)).1.1 t =
      F.level Y V (p.1.1 t) := fun V p t => by
    change (F.level _ V ((F.level _ V).symm (e V p))).1.1 t = _
    rw [Homeomorph.apply_symm_apply]
    exact hepath V p t
  have hφ₂ : ∀ V p, (F.level (homotopyFiberSpectrum f) V (φ.toHom.map V p)).1.2 =
      F.level X V p.1.2 := fun V p => by
    change (F.level _ V ((F.level _ V).symm (e V p))).1.2 = _
    rw [Homeomorph.apply_symm_apply]
    exact heproj V p
  have hψ : ∀ V ω s,
      ((loopCotensor Y).e _ (F.level (loopCotensor Y).obj V (ψ.toHom.map V ω))).1 s =
        F.level Y V ((loopEval (F.functor.obj Y)).map V (ω, s)) := fun V ω s => by
    change (F.level (loopCotensor Y).obj V
      ((F.level (loopCotensor Y).obj V).symm (loopOf V ω))).1 s = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  exact ⟨φ, ψ, hφ₁, hφ₂, fun V => (F.level _ V).symm.bijective.comp (e V).bijective, hψ,
    forget_connecting F f H T n φ hφ₁ hφ₂ ψ hψ⟩

end CoordinateFree.GPrespectrum.OrthogonalComparison
