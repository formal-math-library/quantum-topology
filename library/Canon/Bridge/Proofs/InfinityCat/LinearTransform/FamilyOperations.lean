import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FamilyValues
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.TensorValue

/-!
# Operations of the linear families of an integral transform

A family `T` with squares over the marked objects and the kernels has operations: in a square, the
edges from the family of all entries to the marked object, to the kernel and to the tensored
family are coCartesian, over `[0]` they lie over the two projections and over the fold, and the
square carries the entry of the marked object to that of the value.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.1.

## Main results

* `InfinityCat.transformFamily.nonempty_operations`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

open Operators SymmetricMonoidalInfinityCategory leftModuleOfFunctor

/-- An arrow of the associative monoidal infinity-category over an edge of `N(Δᵒᵖ)`, read in the
symmetric one. -/
private theorem proj_arrow {E : SymmetricMonoidalInfinityCategory.{u}} {K : SSet.{u}}
    (j : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (associativeMonoidalTotal E.proj)) (x : K _⦋0⦌)
    {m : NDelta.{u} 1 _⦋1⦌} {δ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌} {φ : FinPtd.of.{u} 2 ⟶ FinPtd.of 1}
    (hj : ihomEdge (((ihom (Δ[1] : SSet.{u})).map (associativeMonoidal E.proj)).app _
      (j.app _ x)) = m) (hm : m = (NDelta.edgeOf δ).edge)
    (hφ : (DeltaN.cut.{u} 1).map (Quiver.Hom.op (show DeltaN.of.{u}
      (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of (fun _ : Fin 1 => ⦋2⦌) from fun _ => δ)) = φ) :
    E.proj.app _ (arrowOf ((j ≫ (ihom (Δ[1] : SSet.{u})).map
      (pullback.fst E.proj (NDelta.cut 1))).app _ x)).edge = ComposableArrows.mk₁ φ := by
  refine (congrArg (E.proj.app _) ((arrowOf_edge _).trans (ihomEdge_ihomMap _ _))).trans ?_
  exact (proj_app_fst ((ihomEdge_ihomMap _ _).symm.trans (hj.trans hm))).trans
    (congrArg ComposableArrows.mk₁ hφ)

namespace transformFamily

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1} {f : A ⟶ B}
  {E : SymmetricMonoidalInfinityCategory.{u}} {g : A ⟶ associativeMonoidalTotal E.proj}
  {hB : B ⟶ associativeMonoidalTotal E.proj}

/-- **A family with squares has operations.** -/
theorem nonempty_operations (hg : g ≫ associativeMonoidal E.proj = p)
    {ψ : leftModuleOfFunctor qB f ⟶ leftModuleOfFunctor (associativeMonoidal E.proj) g}
    (hψ : ψ ≫ toAlgebra (associativeMonoidal E.proj) g = toAlgebra qB f)
    (hψa : ψ ≫ arrow (associativeMonoidal E.proj) g =
      arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB)
    (k : Domain qB f E ⟶ transformSquares (associativeMonoidal E.proj))
    (hk : k ≫ transformSquares.inputs (associativeMonoidal E.proj) =
      (arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB) ⊗ₘ
        (deltaUnderlying 1 (associativeMonoidal E.proj)).ι)
    {T : Domain qB f E ⟶ leftModuleOfFunctor (associativeMonoidal E.proj) g}
    (hT : T ≫ toAlgebra (associativeMonoidal E.proj) g = fst _ _ ≫ toAlgebra qB f)
    (hTk : T ≫ pullback.snd _ _ = k ≫ transformSquares.output (associativeMonoidal E.proj)) :
    Nonempty (Operations p ψ T) := by
  have hE := isDeltaMonoidal_associativeMonoidal (hq := E.isSymmetricMonoidal) E.proj
  have hc := hE.isCoCartesianFibration
  have := quasicategory_nDelta_one.{u}
  let y : Domain qB f E ⟶ (selfTensored (selfTensored.toBase
      (associativeMonoidal E.proj)) : SSet.{u}) :=
    k ≫ pullback.snd _ _
  let l : Domain qB f E ⟶ (ihom (Δ[1] : SSet.{u})).obj (associativeMonoidalTotal E.proj) :=
    y ≫ selfTensored.source (selfTensored.toBase (associativeMonoidal E.proj)) ≫ (selfTensored
        (associativeMonoidal E.proj)).ι
  let r : Domain qB f E ⟶ (ihom (Δ[1] : SSet.{u})).obj (associativeMonoidalTotal E.proj) :=
    k ≫ pullback.fst _ _ ≫ (coCartesianArrows (associativeMonoidal E.proj)).ι
  let s : Domain qB f E ⟶ (ihom (Δ[1] : SSet.{u})).obj (associativeMonoidalTotal E.proj) :=
    y ≫ (selfTensored (selfTensored.toBase (associativeMonoidal E.proj))).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (selfTensored.source (associativeMonoidal E.proj))
  let F : Domain qB f E ⟶ associativeMonoidalTotal E.proj :=
    y ≫ selfTensored.source (selfTensored.toBase (associativeMonoidal E.proj)) ≫
        selfTensored.source (associativeMonoidal E.proj)
  let M := (ihom (Δ[1] : SSet.{u})).map (pullback.fst E.proj (NDelta.cut 1))
  -- the ends
  have hcond := pullback.condition
    (f := (coCartesianArrows (associativeMonoidal E.proj)).ι ≫
      CartesianMonoidalCategory.lift (arrowEnd _ 0) ((ihom (Δ[1] : SSet.{u})).map
          (associativeMonoidal E.proj)))
    (g := CartesianMonoidalCategory.lift
      (selfTensored.source (selfTensored.toBase (associativeMonoidal E.proj)) ≫
          selfTensored.source (associativeMonoidal E.proj))
      (selfTensored.toBase (selfTensored.toBase (associativeMonoidal E.proj)) ≫
          NDelta.lastIntervalArrow))
  have hc₀ := congrArg (k ≫ · ≫ fst _ _) hcond
  have hc₁ := congrArg (k ≫ · ≫ snd _ _) hcond
  simp only [Category.assoc, lift_fst, lift_snd] at hc₀ hc₁
  have hl₀ : (l ≫ M) ≫ arrowEnd E.total 0 = F ≫ (pullback.fst E.proj (NDelta.cut 1)) := by
    simp only [l, M, F, selfTensored.source, Category.assoc, map_arrowEnd]
  have hr₀ : (r ≫ M) ≫ arrowEnd E.total 0 = F ≫ (pullback.fst E.proj (NDelta.cut 1)) := by
    simp only [r, M, F, y, Category.assoc, map_arrowEnd]
    exact hc₀ =≫ (pullback.fst E.proj (NDelta.cut 1))
  have hs₀ : (s ≫ M) ≫ arrowEnd E.total 0 = F ≫ (pullback.fst E.proj (NDelta.cut 1)) := by
    simp only [s, M, F, selfTensored.source, Category.assoc, map_arrowEnd,
      reassoc_of% map_arrowEnd]
  have hkl := congrArg (· ≫ fst _ _) hk
  have hkr := congrArg (· ≫ snd _ _) hk
  simp only [transformSquares.inputs, Category.assoc, lift_fst, lift_snd, tensorHom_fst,
    tensorHom_snd] at hkl hkr
  have hl₁ : (l ≫ M) ≫ arrowEnd E.total 1 = markedFamily (fst _ _ ≫ ψ) := by
    have h := hkl =≫ (arrowEnd _ 0 ≫ (pullback.fst E.proj (NDelta.cut 1)))
    simp only [Category.assoc, reassoc_of% map_arrowEnd] at h
    refine Eq.trans ?_ (h.trans ?_)
    · simp only [l, y, M, selfTensored.source, selfTensored.toOperad, Category.assoc,
        map_arrowEnd]
      rfl
    · rw [← reassoc_of% map_arrowEnd, ← reassoc_of% hψa]
      rfl
  have hr₁ : (r ≫ M) ≫ arrowEnd E.total 1 = kernelFamily qB f E := by
    have h := hkr =≫ (pullback.fst E.proj (NDelta.cut 1))
    simp only [Category.assoc] at h
    refine Eq.trans ?_ (h.trans ?_)
    · simp only [r, M, Category.assoc, map_arrowEnd]
    · simp only [kernelFamily, associativeUnderlying, Subcomplex.lift_ι]
  have hs₁ : (s ≫ M) ≫ arrowEnd E.total 1 = markedFamily T := by
    have h := hTk =≫ (selfTensored.source (associativeMonoidal E.proj) ≫ (pullback.fst E.proj
        (NDelta.cut 1)))
    simp only [Category.assoc] at h
    refine Eq.trans ?_ (h.symm.trans ?_)
    · simp only [s, y, M, transformSquares.output, selfTensored.toOperad, Category.assoc,
        map_arrowEnd, reassoc_of% map_arrowEnd]
    · simp only [markedFamily, leftModuleOfFunctor.source, Category.assoc]
  have huniv : ∀ (j : Domain qB f E ⟶ (ihom (Δ[1] : SSet.{u})).obj
      (associativeMonoidalTotal E.proj)) {a b} (h₀ : (j ≫ M) ≫ arrowEnd E.total 0 = a)
      (h₁ : (j ≫ M) ≫ arrowEnd E.total 1 = b),
      (∀ x, IsCoCartesianEdge (associativeMonoidal E.proj) (ihomEdge (j.app _ x))) → ∀ X,
        IsUniversalArrow (homotopyIndex E.proj) ((arrowTrans (j ≫ M) h₀ h₁).app X) := by
    intro j a b h₀ h₁ hj X
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
    refine isUniversalArrow_edgeClass E (e := Edge.mk (arrowOf ((j ≫ M).app _ x)).edge _ _) ?_
    exact (congrArg (IsCoCartesianEdge E.proj)
      ((arrowOf_edge _).trans (ihomEdge_ihomMap (pullback.fst E.proj (NDelta.cut 1)) _))).mpr
          (isCoCartesianEdge_fst (hj x))
  have hlift : ∀ (j : Domain qB f E ⟶ (ihom (Δ[1] : SSet.{u})).obj
      (associativeMonoidalTotal E.proj)) {a b} (h₀ : (j ≫ M) ≫ arrowEnd E.total 0 = a)
      (h₁ : (j ≫ M) ≫ arrowEnd E.total 1 = b) (φ : FinPtd.of.{u} 2 ⟶ FinPtd.of 1) x,
      E.proj.app _ (arrowOf ((j ≫ M).app _ x)).edge = ComposableArrows.mk₁ φ →
        (homotopyIndex E.proj).IsHomLift φ
          ((arrowTrans (j ≫ M) h₀ h₁).app (HomotopyCategory.mk x)) :=
    fun j a b h₀ h₁ φ x hx => isHomLift_homMk (projNerve E)
      (Edge.mk (arrowOf ((j ≫ M).app _ x)).edge _ _) φ hx
  have hbase : y ≫ selfTensored.toBase (selfTensored.toBase (associativeMonoidal E.proj)) =
      fst _ _ ≫ toAlgebra qB f ≫ p := by
    have h := hTk =≫ selfTensored.toBase (associativeMonoidal E.proj)
    simp only [Category.assoc, transformSquares.output] at h
    refine Eq.trans ?_ (h.symm.trans ?_)
    · simp only [y, selfTensored.toBase]
      exact Category.assoc _ _ _
    · rw [← reassoc_of% hT, ← hg]
      simp only [toAlgebra, selfTensored.toBase, pullback.condition_assoc]
  have hv₀ : ∀ (v : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌)
      (K : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌),
      (selfTensored.toBase (selfTensored.toBase (associativeMonoidal E.proj))).app _
          (y.app _ (show (Domain qB f E) _⦋0⦌ from (v.1, K))) = NDelta.pt fun _ => ⦋0⦌ :=
    fun v K => (congrArg (fun φ : Domain qB f E ⟶ NDelta.{u} 1 =>
      φ.app _ (show (Domain qB f E) _⦋0⦌ from (v.1, K))) hbase).trans
        ((vertex_mem_fibre_iff _ _ _).1 v.2)
  refine ⟨⟨F ≫ (pullback.fst E.proj (NDelta.cut 1)), arrowTrans (l ≫ M) hl₀ hl₁, arrowTrans (r ≫
      M) hr₀ hr₁,
    arrowTrans (s ≫ M) hs₀ hs₁,
    huniv l _ _ fun x => selfTensored.isCoCartesianEdge_vertex _,
    huniv r _ _ fun x => (vertex_mem_fullSubcomplex_iff _).1
      ((k ≫ pullback.fst _ _).app _ x).2,
    huniv s _ _ fun x => ?_, fun v K => hlift l hl₀ hl₁ _ _ ?_,
    fun v K => hlift r hr₀ hr₁ _ _ ?_, fun v K => hlift s hs₀ hs₁ _ _ ?_,
    fun v K a ha b hb => ?_⟩⟩
  · refine (congrArg (IsCoCartesianEdge (associativeMonoidal E.proj)) (ihomEdge_ihomMap _ _)).mpr ?_
    exact selfTensored.isCoCartesianEdge_source hc
      (selfTensored.isCoCartesianEdge_vertex (y.app _ x))
  · refine proj_arrow l _ (δ := SimplexCategory.δ (Fin.last 2)) ?_
      (NDelta.ihomEdge_markedArrow 1) (by funext (j : Fin 2); fin_cases j <;> rfl)
    refine congrArg ihomEdge ?_
    have h : l ≫ (ihom (Δ[1] : SSet.{u})).map (associativeMonoidal E.proj) =
        y ≫ selfTensored.toBase (selfTensored.toBase (associativeMonoidal E.proj)) ≫
            NDelta.addMarked ≫
          NDelta.markedArrow := by
      simp only [l, Category.assoc, selfTensored.ι_map]
      rw [reassoc_of% selfTensored.source_comp]
    exact (congrArg (fun φ : Domain qB f E ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1) =>
      φ.app _ (show (Domain qB f E) _⦋0⦌ from (v.1, K))) h).trans (congrArg
        (NDelta.markedArrow.app _)
        ((congrArg (NDelta.addMarked.app _) (hv₀ v K)).trans (NDelta.addMarked_pt 0)))
  · refine proj_arrow r _ (m := ihomEdge (NDelta.lastIntervalArrow.app _
      (NDelta.pt fun _ => ⦋0⦌))) (δ := SimplexCategory.δ (0 : Fin 3)) ?_ ?_
      (by funext (j : Fin 2); fin_cases j <;> rfl)
    · refine congrArg ihomEdge ?_
      have h : r ≫ (ihom (Δ[1] : SSet.{u})).map (associativeMonoidal E.proj) =
          y ≫ selfTensored.toBase (selfTensored.toBase (associativeMonoidal E.proj)) ≫
              NDelta.lastIntervalArrow := by
        simp only [r, y, Category.assoc]
        exact hc₁
      exact (congrArg (fun φ : Domain qB f E ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1) =>
        φ.app _ (show (Domain qB f E) _⦋0⦌ from (v.1, K))) h).trans (congrArg
          (NDelta.lastIntervalArrow.app _) (hv₀ v K))
    · refine (ihomEdge_curry_nerveHomotopy _ (op (DeltaN.of fun _ => ⦋0⦌))).trans ?_
      refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
      refine congrArg Quiver.Hom.op (funext fun j => ?_)
      ext i : 3
      fin_cases i <;> rfl
  · refine proj_arrow s _ (m := ihomEdge (((ihom (Δ[1] : SSet.{u})).map NDelta.addMarked).app _
      (NDelta.markedArrow.app _ (NDelta.pt fun _ => ⦋0⦌)))) (δ := SimplexCategory.δ (1 : Fin 3))
      ?_ ?_ (by funext (j : Fin 2); fin_cases j <;> rfl)
    · refine congrArg ihomEdge ?_
      have h : s ≫ (ihom (Δ[1] : SSet.{u})).map (associativeMonoidal E.proj) =
          y ≫ selfTensored.toBase (selfTensored.toBase (associativeMonoidal E.proj)) ≫
              NDelta.markedArrow ≫
            (ihom (Δ[1] : SSet.{u})).map NDelta.addMarked := by
        simp only [s, Category.assoc, ← Functor.map_comp, selfTensored.source_comp]
        simp only [Functor.map_comp]
        rw [reassoc_of% selfTensored.ι_map]
      exact (congrArg (fun φ : Domain qB f E ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1) =>
        φ.app _ (show (Domain qB f E) _⦋0⦌ from (v.1, K))) h).trans (congrArg
          (fun z => ((ihom (Δ[1] : SSet.{u})).map NDelta.addMarked).app _
            (NDelta.markedArrow.app _ z)) (hv₀ v K))
    · rw [ihomEdge_ihomMap, NDelta.ihomEdge_markedArrow]
      refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
      refine congrArg Quiver.Hom.op (funext fun j => ?_)
      ext i : 3
      fin_cases i <;> rfl
  · let x : (Domain qB f E) _⦋0⦌ := show (Domain qB f E) _⦋0⦌ from (v.1, K)
    let ea := (entryEdge a).map (pullback.fst E.proj (NDelta.cut 1))
    let eb := (entryEdge b).map (pullback.fst E.proj (NDelta.cut 1))
    have hab : (((pullback.fst E.proj (NDelta.cut 1))).app _ (g.app _ ((toAlgebra
        (associativeMonoidal E.proj) g).app _ a.1)) : E.total _⦋0⦌) =
        ((pullback.fst E.proj (NDelta.cut 1))).app _ (g.app _ ((toAlgebra
            (associativeMonoidal E.proj) g).app _ b.1)) := by
      refine congrArg (fun z => ((pullback.fst E.proj (NDelta.cut 1))).app _ (g.app _ z)) ?_
      rw [ha, hb]
      exact (congrArg (fun φ : leftModuleOfFunctor qB f ⟶ A => φ.app _ v.1) hψ).trans
        (congrArg (fun φ : Domain qB f E ⟶ A => φ.app _ x) hT).symm
    let mkSource : (leftModuleOfFunctor (associativeMonoidal E.proj) g) _⦋0⦌ →
        ((truncation 2).obj E.total).HomotopyCategory := fun z =>
      HomotopyCategory.mk (V := (truncation 2).obj E.total) (((pullback.fst E.proj
          (NDelta.cut 1))).app _
        ((source (associativeMonoidal E.proj) g).app _ z))
    let ea' := Edge.mk ea.edge
      (ea.src_eq.trans (congrArg (fun z => ((pullback.fst E.proj (NDelta.cut 1))).app _ ((source
          (associativeMonoidal E.proj) g).app _ z)) ha))
      (ea.tgt_eq.trans hab)
    let eb' := Edge.mk eb.edge
      (eb.src_eq.trans (congrArg (fun z => ((pullback.fst E.proj (NDelta.cut 1))).app _ ((source
          (associativeMonoidal E.proj) g).app _ z)) hb)) eb.tgt_eq
    refine ⟨congrArg mkSource ha.symm, congrArg mkSource hb.symm,
      congrArg HomotopyCategory.mk hab, ?_⟩
    have hra : eqToHom (congrArg mkSource ha.symm) ≫
        edgeClass E ea ≫ eqToHom (congrArg HomotopyCategory.mk hab) = edgeClass E ea' :=
      TwoCells.eqToHom_homMk_eqToHom (E := E.total) ea.toTruncated ea'.toTruncated rfl _ _
    have hrb : eqToHom (congrArg mkSource hb.symm) ≫ edgeClass E eb = edgeClass E eb' := by
      have := TwoCells.eqToHom_homMk_eqToHom (E := E.total) eb.toTruncated eb'.toTruncated rfl
        (congrArg mkSource hb.symm) rfl
      rw [eqToHom_refl, Category.comp_id] at this
      exact this
    simp only [Category.assoc]
    refine (congrArg (_ ≫ ·) hra).trans (Eq.trans ?_ (congrArg (_ ≫ ·) hrb).symm)
    let z := y.app _ x
    let ρ := arrowOf ((selfTensored (selfTensored.toBase (associativeMonoidal E.proj))).ι.app _ z)
    refine HoCat.square_congr (homMk_arrowOf_square (ρ.map ((selfTensored
        (associativeMonoidal E.proj)).ι ≫ M))) rfl
      (a' := Edge.mk (arrowOf ((l ≫ M).app _ x)).edge _ _) (b' := ea') (d' := eb')
      (c' := Edge.mk (arrowOf ((s ≫ M).app _ x)).edge _ _) ?_ ?_ ?_
    · refine (congrArg (fun φ : (ihom (Δ[1] : SSet.{u})).obj _ ⟶ E.total => φ.app _ _)
        (map_arrowEnd (pullback.fst E.proj (NDelta.cut 1)) 1)).trans ?_
      refine congrArg (((pullback.fst E.proj (NDelta.cut 1))).app _) ?_
      refine ((congrArg (fun e => (selfTensored.toOperad (associativeMonoidal E.proj)).app _ e)
        (arrowOf_edge _)).trans (ihomEdge_ihomMap _ _).symm).trans ?_
      refine Eq.trans ?_ (arrowOf_edge _).symm
      refine congrArg ihomEdge ?_
      rw [ha]
      exact (congrArg (fun φ : Domain qB f E ⟶ (ihom (Δ[1] : SSet.{u})).obj _ => φ.app _ x)
        hkl).trans (congrArg (fun φ : leftModuleOfFunctor qB f ⟶
          (ihom (Δ[1] : SSet.{u})).obj _ => φ.app _ v.1) hψa).symm
    · refine (congrArg (fun φ : (ihom (Δ[1] : SSet.{u})).obj _ ⟶ E.total => φ.app _ _)
        (map_arrowEnd (pullback.fst E.proj (NDelta.cut 1)) 0)).trans ?_
      refine Eq.trans ?_ ((arrowOf_edge _).trans (ihomEdge_ihomMap _ _)).symm
      refine congrArg (((pullback.fst E.proj (NDelta.cut 1))).app _) ?_
      exact (congrArg (fun e => (selfTensored.source (associativeMonoidal E.proj)).app _ e)
        (arrowOf_edge _)).trans (ihomEdge_ihomMap _ _).symm
    · refine ((arrowOf_edge _).trans (ihomEdge_ihomMap _ _)).trans ?_
      refine congrArg (((pullback.fst E.proj (NDelta.cut 1))).app _) ?_
      refine Eq.trans ?_ (arrowOf_edge _).symm
      refine congrArg ihomEdge ?_
      rw [hb]
      exact (congrArg (fun φ : Domain qB f E ⟶ (ihom (Δ[1] : SSet.{u})).obj _ => φ.app _ x)
        (hTk =≫ (selfTensored (associativeMonoidal E.proj)).ι)).symm

end transformFamily

end InfinityCat
