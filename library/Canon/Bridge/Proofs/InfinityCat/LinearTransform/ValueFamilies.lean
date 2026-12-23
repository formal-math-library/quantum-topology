import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LeftTensored
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ModuleFinal
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleMap
import Canon.Lemmas.InfinityCat.LinearTransform.RightAdjointFinal
import Canon.Lemmas.InfinityCat.LinearTransform.RightAdjointValue
import Canon.Lemmas.InfinityCat.LinearTransform.Sections
import Canon.Lemmas.InfinityCat.LinearTransform.UnderlyingEdge

/-!
# Families of values of a right adjoint

Let `hC : C ⟶ E` be a monoidal functor and `T` a family, over `A`, of linear functors from `M` to
`E`.  A family `Φ` of functors from `M` to `C` has values of a right adjoint of `hC` at `T` if
arrows over `A` from their images to `T` exhibit such values at the underlying objects.  By
linearity and the Segal condition the arrows of a family of linear functors with this property are
final over their targets, so two families with values at one `T` are naturally equivalent.

## Main results

* `InfinityCat.leftModuleOfFunctor.isFinalOver_valueFamily`: the arrows are final.
* `InfinityCat.areNaturallyEquivalent_of_valueFamilies`: **uniqueness**.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A M C E X : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {g : A ⟶ C}
  {hC : C ⟶ E} {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE (g ≫ hC)}
  {T : M ⊗ X ⟶ leftModuleOfFunctor qE (g ≫ hC)}
  {m : M ⊗ X ⟶ vertArrows (leftModuleOfFunctor.toAlgebra qE (g ≫ hC)) φ T}

namespace leftModuleOfFunctor

/-- The marked source of an edge over the last vertex of `[n]` lies over the edge that keeps the
last cell. -/
theorem source_app_lastCell (hg : IsMonoidalFunctor p qC g)
    (e : (leftModuleOfFunctor qC g) _⦋1⦌) (n : ℕ)
    (he : (toAlgebra qC g ≫ p).app _ e = (NDelta.lastVertexEdge n).edge) :
    qC.app _ ((source qC g).app _ e) = NDelta.lastCell n := by
  have h : source qC g ≫ qC = toAlgebra qC g ≫ p ≫ NDelta.addMarked := by
    rw [source, Category.assoc, selfTensored.source_comp, selfTensored.toBase, toAlgebra, ← hg.1]
    simp only [Category.assoc, pullback.condition_assoc]
  rw [← NatTrans.comp_app_apply, h, ← Category.assoc, NatTrans.comp_app_apply, he]
  exact NDelta.addMarked_lastVertexEdge n

/-- The cylinder of an arrow of a family, read at that arrow alone. -/
theorem arrow_const_source (k : (M ⊗ X : SSet.{u}) _⦋0⦌) :
    lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
        vertArrows.arrow (SSet.const (X := Δ[0]) (m.app _ k)) ≫ source qE (g ≫ hC) =
      lift (𝟙 Δ[1]) (SSet.const k) ≫ vertArrows.arrow m ≫ source qE (g ≫ hC) := by
  rw [← const_comp (X := Δ[0]) k m, vertArrows.arrow_comp, Category.assoc,
    lift_whiskerLeft_assoc, comp_const]

/-- **The arrows of a family of linear functors with values of a right adjoint are final over
their targets.** -/
theorem isFinalOver_valueFamily {P : (M ⟶ leftModuleOfFunctor qC g) → Prop}
    (hp : IsCoCartesianFibration p) (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE)
    (hr : IsCoCartesianFibration (r ≫ p)) (hg : IsMonoidalFunctor p qC g)
    (hhC : IsMonoidalFunctor qC qE hC)
    (hφ : φ ≫ toAlgebra qE (g ≫ hC) = toAlgebra qC g)
    (hφa : φ ≫ arrow qE (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    (hT : T ≫ toAlgebra qE (g ≫ hC) = fst _ _ ≫ r)
    (hTs : ∀ (x : X _⦋0⦌) (e : M _⦋1⦌), IsCoCartesianEdge (r ≫ p) e →
      IsCoCartesianEdge qE ((lift (𝟙 M) (SSet.const x) ≫ T ≫ source qE (g ≫ hC)).app _ e))
    {Φ : X ⟶ (linearFunctorsOn p r (toAlgebra qC g) P : SSet.{u})}
    (hm₁ : m ≫ vertArrows.π₁ _ φ T = 𝟙 _)
    (hm₀ : m ≫ vertArrows.π₀ _ φ T = MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _))
    (hval : ∀ k : (M ⊗ X : SSet.{u}) _⦋0⦌, (r ≫ p).app _ k.1 = NDelta.pt (fun _ => ⦋0⦌) →
      IsRightAdjointValue hC hhC.1
        ((source qC g).app _ ((m ≫ vertArrows.π₀ _ φ T).app _ k))
        (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ vertArrows.arrow m ≫
          source qE (g ≫ hC))))
    (k : (M ⊗ X : SSet.{u}) _⦋0⦌) :
    IsFinalOver (vertArrows.π₁ (toAlgebra qE (g ≫ hC)) φ T) (m.app _ k) := by
  have := quasicategory_nDelta_one.{u}
  have hCc := hqC.isCoCartesianFibration
  have hEc := hqE.isCoCartesianFibration
  have := hCc.1
  have := hEc.1
  let N := leftModuleOfFunctor qE (g ≫ hC)
  let V := MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _)
  -- the same arrow among those into all objects
  let z := m.app _ k
  obtain ⟨z₁', hz₀, hz₁, hza⟩ := vertArrows.exists_lift
    (q := toAlgebra qE (g ≫ hC)) (f₀ := φ) (f₁ := 𝟙 N)
    (SSet.const ((vertArrows.π₀ _ φ T).app _ z)) (SSet.const (T.app _ k))
    (vertArrows.arrow (SSet.const (X := Δ[0]) z))
    (by rw [vertArrows.endIncl_zero_arrow, ← Category.assoc, const_comp])
    (by
      rw [vertArrows.endIncl_one_arrow, ← Category.assoc, const_comp, Category.comp_id]
      refine (const_comp _ T).trans (congrArg (fun y => SSet.const (T.app _ y)) ?_)
      rw [← NatTrans.comp_app_apply, hm₁]
      rfl)
    (by rw [vertArrows.arrow_comp_proj, ← Category.assoc (SSet.const z), const_comp])
  let z₁ := SSet.yonedaEquiv z₁'
  have hz₁c : SSet.const (X := Δ[0]) z₁ = z₁' := by
    rw [← SSet.yonedaEquiv_symm_zero]
    exact Equiv.symm_apply_apply _ _
  have hz₁₀ : (vertArrows.π₀ _ φ (𝟙 N)).app _ z₁ = (vertArrows.π₀ _ φ T).app _ z := by
    rw [← SSet.yonedaEquiv_comp, hz₀, SSet.yonedaEquiv_const]
  have hz₁₁ : (vertArrows.π₁ _ φ (𝟙 N)).app _ z₁ = T.app _ k := by
    rw [← SSet.yonedaEquiv_comp, hz₁, SSet.yonedaEquiv_const]
  suffices h : IsFinalOver (vertArrows.π₁ (toAlgebra qE (g ≫ hC)) φ (𝟙 N)) z₁ by
    have h' : ∀ (f₁ : _ ⟶ N) (hf₁ : f₁ = T ≫ 𝟙 N)
        (y : (vertArrows (toAlgebra qE (g ≫ hC)) φ f₁) _⦋0⦌),
        (vertArrows.π₀ _ φ f₁).app _ y = (vertArrows.π₀ _ φ T).app _ z →
        (vertArrows.π₁ _ φ f₁).app _ y = k →
        vertArrows.arrow (SSet.const (X := Δ[0]) y) =
          vertArrows.arrow (SSet.const (X := Δ[0]) z) →
        IsFinalOver (vertArrows.π₁ (toAlgebra qE (g ≫ hC)) φ f₁) y := by
      intro f₁ hf₁ y h₀ h₁ ha
      subst hf₁
      exact vertArrows.isFinalOver_of_comp T y z₁ (hz₁₀.trans h₀.symm) (by rw [hz₁₁, h₁])
        (by rw [hz₁c, hza, ha]) h
    exact h' T (Category.comp_id T).symm z rfl (by rw [← NatTrans.comp_app_apply, hm₁]; rfl) rfl
  -- the edge to the underlying infinity-category
  obtain ⟨n, hn⟩ := NDelta.exists_pt_eq ((r ≫ p).app _ k.1)
  obtain ⟨e, he₁, heq, hec⟩ := hr.2 k.1 (NDelta.lastVertexEdge n).edge
    ((NDelta.lastVertexEdge n).src_eq.trans hn)
  let η : Δ[1] ⟶ M ⊗ X := lift (SSet.yonedaEquiv.symm e) (SSet.const k.2)
  have hη : ∀ i : Fin 2, η.app _ (stdSimplex.obj₀Equiv.symm i) =
      ((SSet.yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm i), k.2) := fun i =>
    Prod.ext rfl (InfinityCat.const_app_vertex (X := Δ[1]) k.2 (stdSimplex.obj₀Equiv.symm i))
  have hη₀ : η.app _ (stdSimplex.obj₀Equiv.symm 0) = k :=
    (hη 0).trans (Prod.ext ((yonedaEquiv_symm_app_zero e).trans he₁) rfl)
  -- the image of the edge is coCartesian
  have hval' : ∀ {Y : SSet.{u}} (F : M ⊗ X ⟶ Y),
      SSet.yonedaEquiv (η ≫ F) = (lift (𝟙 _) (SSet.const k.2) ≫ F).app _ e := fun F => by
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv e, ← SSet.yonedaEquiv_comp, ← Category.assoc,
      comp_lift, Category.comp_id, comp_const]
  have hlin : IsCoCartesianEdge (toAlgebra qC g ≫ p) (SSet.yonedaEquiv (η ≫ V)) := by
    rw [hval']
    refine (congrArg (fun F : M ⟶ leftModuleOfFunctor qC g =>
      IsCoCartesianEdge (toAlgebra qC g ≫ p) (F.app (op ⦋1⦌) e)) ?_).mp
      ((linearFunctorsOn_vertex (Φ.app _ k.2)).1.2 e hec)
    exact homVertexEquiv_symm_family (Φ ≫ Subcomplex.ι _) k.2
  have hVr : V ≫ toAlgebra qC g = fst _ _ ≫ r :=
    uncurry_sections_comp (Φ ≫ Subcomplex.homOfLE (inf_le_left.trans inf_le_left))
  let c : C _⦋1⦌ := (source qC g).app _ (SSet.yonedaEquiv (η ≫ V))
  have hcq : qC.app _ c = NDelta.lastCell n := by
    refine source_app_lastCell hg _ n ?_
    rw [← SSet.yonedaEquiv_comp, Category.assoc, reassoc_of% hVr, lift_fst_assoc,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, heq]
  let R : Δ[1] ⊗ Δ[1] ⟶ E :=
    lift (snd _ _) (fst _ _ ≫ η) ≫ vertArrows.arrow m ≫ source qE (g ≫ hC)
  have hR : ∀ (i : Δ[1] ⟶ Δ[1]), lift i (𝟙 Δ[1]) ≫ R =
      lift (𝟙 Δ[1]) (i ≫ η) ≫ vertArrows.arrow m ≫ source qE (g ≫ hC) := fun i => by
    simp only [R, comp_lift_assoc, lift_snd, lift_fst_assoc]
  have hside : ∀ j : Fin 2, lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ R =
      η ≫ endIncl j _ ≫ vertArrows.arrow m ≫ source qE (g ≫ hC) := fun j => by
    simp only [R, comp_lift_assoc, lift_snd, lift_fst_assoc, Category.id_comp, Category.comp_id,
      comp_const]
  have hside₀ : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ R =
      SSet.yonedaEquiv.symm c ≫ hC := by
    rw [hside, reassoc_of% vertArrows.endIncl_zero_arrow, reassoc_of% hm₀,
      IsMonoidalFunctor.moduleMap_source hφa]
    simp only [c, V, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, Category.assoc]
  -- the value of the right adjoint at the end
  let k₁ := η.app _ (stdSimplex.obj₀Equiv.symm 1)
  have hk₁ : (r ≫ p).app _ k₁.1 = NDelta.pt (fun _ => ⦋0⦌) := by
    rw [show k₁.1 = (SSet.yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm 1) from
        congrArg Prod.fst (hη 1), yonedaEquiv_symm_app_one, δ_naturality_apply, heq]
    exact (NDelta.lastVertexEdge n).tgt_eq
  obtain ⟨mA, hmA₀, hmAe, hmAf⟩ := (hval _ hk₁).exists_isFinalOver
  refine IsMonoidalFunctor.isFinalOver_moduleMap hp hqC hqE hg hhC hφ hφa z₁ n ?_ c
    ((hg.isCoCartesianEdge_module_iff hp hCc _).1 hlin).2 hcq ?_ R ?_ ?_ hside₀ ?_ mA ?_ ?_ hmAf
  · rw [hz₁₁, ← NatTrans.comp_app_apply T, hT, ← NatTrans.comp_app_apply]
    exact hn.symm
  · rw [hz₁₀]
    simp only [c, ← δ_naturality_apply]
    refine congrArg ((source qC g).app _) ?_
    rw [← NatTrans.comp_app_apply, hm₀, ← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply,
      NatTrans.comp_app_apply, hη₀]
  · have hgE : IsMonoidalFunctor p qE (g ≫ hC) :=
      ⟨hg.comp_proj hhC, fun e he => hhC.2 _ (hg.2 e he)⟩
    have hb : vertArrows.arrow m ≫ toAlgebra qE (g ≫ hC) = snd _ _ ≫ fst _ _ ≫ r := by
      rw [vertArrows.arrow_comp_proj, hφ, reassoc_of% hm₀, hVr]
    simp only [R, Category.assoc, source_comp hgE.1]
    rw [reassoc_of% hb, lift_snd_assoc, Category.assoc, lift_fst_assoc]
    refine congrArg (fst _ _ ≫ ·) (SSet.yonedaEquiv.injective ?_)
    rw [← Category.assoc r, SSet.yonedaEquiv_comp, NatTrans.comp_app_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, heq]
    exact NDelta.addMarked_lastVertexEdge n
  · intro i
    rw [hside]
    fin_cases i
    · have := hside₀
      rw [hside] at this
      change IsCoCartesianEdge qE (SSet.yonedaEquiv
        (η ≫ endIncl 0 _ ≫ vertArrows.arrow m ≫ source qE (g ≫ hC)))
      rw [this, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hhC.2 _ ((hg.isCoCartesianEdge_module_iff hp hCc _).1 hlin).2
    · change IsCoCartesianEdge qE (SSet.yonedaEquiv
        (η ≫ endIncl 1 _ ≫ vertArrows.arrow m ≫ source qE (g ≫ hC)))
      rw [reassoc_of% vertArrows.endIncl_one_arrow, reassoc_of% hm₁, hval']
      exact hTs k.2 e hec
  · rw [hR, const_comp, hη₀, hz₁c, hza, arrow_const_source]
  · rw [hmA₀, hm₀]
    change (source qC g).app _ (V.app _ k₁) = _
    simp only [c, ← δ_naturality_apply]
    rw [← yonedaEquiv_symm_app_one, Equiv.symm_apply_apply]
    rfl
  · apply SSet.yonedaEquiv.injective.comp
      (show Function.Injective (fun r : Δ[0] ⊗ Δ[1] ⟶ E =>
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ r) from fun r r' hr => by
        have hs : snd (Δ[0] : SSet.{u}) Δ[1] ≫
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) = 𝟙 _ :=
          CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
        simpa only [reassoc_of% hs] using congrArg (snd (Δ[0] : SSet.{u}) Δ[1] ≫ ·) hr)
    refine hmAe.trans (congrArg SSet.yonedaEquiv ?_)
    beta_reduce
    rw [lift_snd_assoc, Category.id_comp, hR, const_comp]

/-- An edge between the arrows of two families with values of a right adjoint at an underlying
object, over that object, has invertible source. -/
theorem isInvertibleEdge_valueFamily (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE)
    (hg : IsMonoidalFunctor p qC g) (hhC : IsMonoidalFunctor qC qE hC)
    (hφ : φ ≫ toAlgebra qE (g ≫ hC) = toAlgebra qC g)
    (hφa : φ ≫ arrow qE (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    (hT : T ≫ toAlgebra qE (g ≫ hC) = fst _ _ ≫ r)
    {m' : M ⊗ X ⟶ vertArrows (toAlgebra qE (g ≫ hC)) φ T}
    (hval : ∀ k : (M ⊗ X : SSet.{u}) _⦋0⦌, (r ≫ p).app _ k.1 = NDelta.pt (fun _ => ⦋0⦌) →
      IsRightAdjointValue hC hhC.1
        ((source qC g).app _ ((m ≫ vertArrows.π₀ _ φ T).app _ k))
        (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ vertArrows.arrow m ≫
          source qE (g ≫ hC))))
    (hval' : ∀ k : (M ⊗ X : SSet.{u}) _⦋0⦌, (r ≫ p).app _ k.1 = NDelta.pt (fun _ => ⦋0⦌) →
      IsRightAdjointValue hC hhC.1
        ((source qC g).app _ ((m' ≫ vertArrows.π₀ _ φ T).app _ k))
        (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ vertArrows.arrow m' ≫
          source qE (g ≫ hC))))
    (kx : (M ⊗ X : SSet.{u}) _⦋0⦌) (hkp : (r ≫ p).app _ kx.1 = NDelta.pt fun _ => ⦋0⦌)
    (d : Δ[1] ⟶ vertArrows (toAlgebra qE (g ≫ hC)) φ T)
    (hd₁ : d ≫ vertArrows.π₁ _ φ T = SSet.const kx)
    (hd₀ : d.app _ (stdSimplex.obj₀Equiv.symm 0) = m.app _ kx)
    (hd₀' : d.app _ (stdSimplex.obj₀Equiv.symm 1) = m'.app _ kx) :
    IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (d ≫ vertArrows.π₀ _ φ T))) := by
  have := quasicategory_nDelta_one.{u}
  have hCc := hqC.isCoCartesianFibration
  have := hCc.1
  have := hqE.isCoCartesianFibration.1
  have : Quasicategory C := quasicategory_of_innerFibration qC
  have hgE : IsMonoidalFunctor p qE (g ≫ hC) :=
    ⟨hg.comp_proj hhC, fun e he => hhC.2 _ (hg.2 e he)⟩
  have hv := hval _ hkp
  have hv' := hval' _ hkp
  let a : A _⦋0⦌ := r.app _ kx.1
  let ω := d ≫ vertArrows.π₀ (toAlgebra qE (g ≫ hC)) φ T
  have hωA : ω ≫ toAlgebra qC g = SSet.const a := by
    rw [Category.assoc, ← hφ, ← vertArrows.π₁_comp_proj, reassoc_of% hd₁, hT]
    exact (const_comp _ _).trans rfl
  refine isInvertibleEdge_of_source hCc ω a hωA ?_
  let S : Δ[1] ⊗ Δ[1] ⟶ E :=
    lift (snd _ _) (fst _ _) ≫ vertArrows.arrow d ≫ source qE (g ≫ hC)
  have hcor : NDelta.addMarked.{u}.app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌) = NDelta.corolla 1 :=
    ComposableArrows.ext₀ rfl
  have hend : ∀ j : Fin 2,
      lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 Δ[1]) ≫ S =
        lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
          vertArrows.arrow (SSet.const (X := Δ[0]) (d.app _ (stdSimplex.obj₀Equiv.symm j))) ≫
            source qE (g ≫ hC) := fun j => by
    rw [← const_comp (X := Δ[0]) (stdSimplex.obj₀Equiv.symm j) d, vertArrows.arrow_comp,
      Category.assoc, lift_whiskerLeft_assoc, comp_const]
    simp only [S, comp_lift_assoc, lift_snd, lift_fst]
  have hinv := isInvertibleEdge_of_isRightAdjointValue hv hv' (ω ≫ source qC g) S
    ((source qE (g ≫ hC)).app _ (T.app _ kx))
    (by
      rw [Category.assoc, source_comp hg.1, Category.assoc (toAlgebra qC g), reassoc_of% hωA, const_comp, NatTrans.comp_app_apply]
      exact congrArg SSet.const ((congrArg _ hkp).trans hcor))
    (by
      rw [Category.assoc, Category.assoc, source_comp hgE.1, Category.assoc,
        reassoc_of% vertArrows.arrow_comp_proj, reassoc_of% hφ, lift_snd_assoc]
      have : d ≫ vertArrows.π₀ _ φ T ≫ toAlgebra qC g = SSet.const a :=
        (Category.assoc _ _ _).symm.trans hωA
      rw [reassoc_of% this, const_comp, comp_const, NatTrans.comp_app_apply]
      exact congrArg SSet.const ((congrArg _ hkp).trans hcor))
    (by
      have h₀ := vertArrows.endIncl_zero_arrow d
      have hs := IsMonoidalFunctor.moduleMap_source hφa
      rw [Category.assoc, ← hs]
      simp only [S, ← Category.assoc]
      refine congrArg (· ≫ source qE (g ≫ hC)) ?_
      refine Eq.trans ?_ (h₀.trans (Category.assoc _ _ _).symm)
      refine congrArg (· ≫ vertArrows.arrow d) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
        simp)
    (by
      have h₁ := vertArrows.endIncl_one_arrow d
      erw [reassoc_of% hd₁, const_comp] at h₁
      refine Eq.trans ?_ (const_comp (X := Δ[1]) (T.app _ kx) (source qE (g ≫ hC)))
      simp only [S, ← Category.assoc]
      refine congrArg (· ≫ source qE (g ≫ hC)) ?_
      rw [← h₁]
      refine congrArg (· ≫ vertArrows.arrow d) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
        simp)
    (by simp only [ω, NatTrans.comp_app_apply, hd₀])
    (by simp only [ω, NatTrans.comp_app_apply, hd₀'])
    (by rw [hend, hd₀, Equiv.symm_apply_apply, arrow_const_source])
    (by rw [hend, hd₀', Equiv.symm_apply_apply, arrow_const_source])
  exact (isInvertibleEdge_iff_edge _).1 hinv

end leftModuleOfFunctor

open leftModuleOfFunctor in
/-- **Families of values of a right adjoint are unique.** Two families of linear functors with
values of a right adjoint at one family of targets are naturally equivalent. -/
theorem areNaturallyEquivalent_of_valueFamilies {P : (M ⟶ leftModuleOfFunctor qC g) → Prop}
    (hp : IsDeltaMonoidal 1 p) (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE)
    (hr : IsCoCartesianFibration (r ≫ p)) (hg : IsMonoidalFunctor p qC g)
    (hhC : IsMonoidalFunctor qC qE hC)
    (hφ : φ ≫ toAlgebra qE (g ≫ hC) = toAlgebra qC g)
    (hφa : φ ≫ arrow qE (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    (hT : T ≫ toAlgebra qE (g ≫ hC) = fst _ _ ≫ r)
    (hTs : ∀ (x : X _⦋0⦌) (e : M _⦋1⦌), IsCoCartesianEdge (r ≫ p) e →
      IsCoCartesianEdge qE ((lift (𝟙 M) (SSet.const x) ≫ T ≫ source qE (g ≫ hC)).app _ e))
    {Φ Φ' : X ⟶ (linearFunctorsOn p r (toAlgebra qC g) P : SSet.{u})}
    {m' : M ⊗ X ⟶ vertArrows (toAlgebra qE (g ≫ hC)) φ T}
    (hm₁ : m ≫ vertArrows.π₁ _ φ T = 𝟙 _) (hm'₁ : m' ≫ vertArrows.π₁ _ φ T = 𝟙 _)
    (hm₀ : m ≫ vertArrows.π₀ _ φ T = MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _))
    (hm'₀ : m' ≫ vertArrows.π₀ _ φ T = MonoidalClosed.uncurry (Φ' ≫ Subcomplex.ι _))
    (hval : ∀ k : (M ⊗ X : SSet.{u}) _⦋0⦌, (r ≫ p).app _ k.1 = NDelta.pt (fun _ => ⦋0⦌) →
      IsRightAdjointValue hC hhC.1
        ((source qC g).app _ ((m ≫ vertArrows.π₀ _ φ T).app _ k))
        (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ vertArrows.arrow m ≫
          source qE (g ≫ hC))))
    (hval' : ∀ k : (M ⊗ X : SSet.{u}) _⦋0⦌, (r ≫ p).app _ k.1 = NDelta.pt (fun _ => ⦋0⦌) →
      IsRightAdjointValue hC hhC.1
        ((source qC g).app _ ((m' ≫ vertArrows.π₀ _ φ T).app _ k))
        (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ vertArrows.arrow m' ≫
          source qE (g ≫ hC)))) :
    AreNaturallyEquivalent Φ Φ' := by
  have := quasicategory_nDelta_one.{u}
  have hpc := hp.isCoCartesianFibration
  have := (isIsofibration_toAlgebra (f := g) hpc hqC.isCoCartesianFibration).2.2.1
  exact areNaturallyEquivalent_of_vertArrows_sections (hg.isLeftTensored_module hp hqC) hr hφ hT
    hm₁ hm'₁ hm₀ hm'₀
    (isFinalOver_valueFamily hpc hqC hqE hr hg hhC hφ hφa hT hTs hm'₁ hm'₀ hval')
    fun k x d hd₁ hd₀ hd₀' => isInvertibleEdge_valueFamily hqC hqE hg hhC hφ hφa hT hval hval'
      _ ((vertex_mem_fibre_iff _ _ _).1 k.2) d hd₁ hd₀ hd₀'

end InfinityCat
