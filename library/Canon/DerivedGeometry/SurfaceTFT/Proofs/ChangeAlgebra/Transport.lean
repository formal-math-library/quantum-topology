import Canon.InfinityCat.ModuleForget
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.InvertibleTransport
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.InvertibleValues
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.RestrictionValue
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations

/-!
# Transport of modules along an invertible map of algebras

Transport along an invertible edge of commutative algebras keeps underlying objects, carries the
regular module to a module equivalent to the regular one, by the value of the edge on underlying
objects, and carries restricted modules to restricted modules.

See more: Lurie, *Higher algebra*, Section 3.4.3 and Theorem 4.5.3.1.

## Main results

* `FieldTheoryResults.SurfaceTFT.exists_transport_forget`: underlying objects and the regular module.
* `FieldTheoryResults.SurfaceTFT.vertexIso_transport_restriction`: restricted modules.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.commutativeModules

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

/-- An edge with the source of an invertible edge of a quasicategory factors through it, and by an
invertible edge if it is itself invertible. -/
theorem exists_compStruct_of_isInvertibleEdge {E : SSet.{u}} [Quasicategory E] {x y z : E _⦋0⦌}
    (a : Edge x y) (ha : InfinityCat.IsInvertibleEdge a) (c : Edge x z) :
    ∃ b : Edge y z, Nonempty (Edge.CompStruct a b c) ∧
      (InfinityCat.IsInvertibleEdge c → InfinityCat.IsInvertibleEdge b) := by
  have := (isInvertibleEdge_iff_isIso_class a).1 ha
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq
    (inv (Truncated.HomotopyCategory.homMk a.toTruncated) ≫
      Truncated.HomotopyCategory.homMk c.toTruncated)
  refine ⟨b, (TwoCells.nonempty_compStruct_iff a b c).2 (by rw [hb, IsIso.hom_inv_id_assoc]),
    fun hc => ?_⟩
  have := (isInvertibleEdge_iff_isIso_class c).1 hc
  rw [isInvertibleEdge_iff_isIso_class, hb]
  infer_instance

/-- In a triangle of a quasicategory whose first and long sides are invertible, so is the
second. -/
theorem isInvertibleEdge_of_compStruct {E : SSet.{u}} [Quasicategory E] {x y z : E _⦋0⦌}
    {a : Edge x y} {b : Edge y z} {c : Edge x z} (s : Edge.CompStruct a b c)
    (ha : InfinityCat.IsInvertibleEdge a) (hc : InfinityCat.IsInvertibleEdge c) :
    InfinityCat.IsInvertibleEdge b := by
  have := (isInvertibleEdge_iff_isIso_class a).1 ha
  have := (isInvertibleEdge_iff_isIso_class c).1 hc
  rw [isInvertibleEdge_iff_isIso_class]
  have e := Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated
  have : IsIso (Truncated.HomotopyCategory.homMk a.toTruncated ≫
      Truncated.HomotopyCategory.homMk b.toTruncated) := by rw [e]; infer_instance
  exact IsIso.of_isIso_comp_left (Truncated.HomotopyCategory.homMk a.toTruncated) _

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}
  {A B A' : (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} {f : Edge A B}

variable (q) in
/-- An edge of algebras gives an edge of their regular modules whose underlying edge is the value
of the edge of algebras. -/
theorem exists_regularModule_edge_value (φ : Edge A B) :
    ∃ e : Edge (X := commutativeModules q) (regularModule q A).1.1 (regularModule q B).1.1,
      (toAlgebras q).app _ e.edge = φ.edge ∧
        (toFinPointed q).app _ e.edge = NFin.{u}.σ 0 (NFin.pt 1) ∧
        (forget q).app _ e.edge =
          (algebraEval q).app _ (φ.edge, NFin.{u}.σ 0 (NFin.pt 1)) := by
  let a := SSet.yonedaEquiv.symm φ.edge
  let x : CommutativeModuleSimplex q ⦋1⦌ :=
    { chain := SSet.const (NFin.pt 1)
      algebra := a
      map := (matchedPairs (SSet.const (NFin.pt 1)) semiInertArrows.source).ι ≫
        lift (fst _ _ ≫ a) (snd _ _ ≫ semiInertArrows.target) ≫ algebraEval q
      map_proj := by simp only [Category.assoc, algebraEval_comp, lift_snd]
      map_null := fun _ _ _ => rfl
      map_inert := fun v p hv hp => by
        have h := ((isOperadMap_algebraSection q (a.app _ v)).2
          (semiInertArrows.target.app _ p.1.2)
          ⟨hp, fun n σ₀ τ h _ => ⟨τ, h.symm.trans (Category.comp_id σ₀), Category.comp_id τ⟩⟩).2
        have e₀ : a.app _ p.1.1 = (SSet.const (a.app _ v) :
            (Δ[1] : SSet.{u}) ⟶
                (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})).app _ p.1.1 := by
          rw [hv]
          exact app_σ_eq_const a v
        change IsCoCartesianEdge q ((algebraEval q).app _
          (a.app _ p.1.1, semiInertArrows.target.app _ p.1.2))
        rwa [e₀, algebraEval_app_const] }
  have hend : ∀ (i : Fin 2) (w : (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌),
      (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).δ i φ.edge = w →
        (commutativeModules q).δ i x = (regularModule q w).1.1 := by
    intro i w hw
    have key : SSet.stdSimplex.map (SimplexCategory.δ i) ≫ a = SSet.const w :=
      SSet.yonedaEquiv.injective (((yonedaEquiv_naturality (SimplexCategory.δ i) a).symm.trans
        ((congrArg _ (Equiv.apply_symm_apply _ _)).trans hw)).trans (yonedaEquiv_const w).symm)
    refine CommutativeModuleSimplex.ext (comp_const _ _) key fun Δ p p' e => ?_
    change (algebraEval q).app Δ ((SSet.stdSimplex.map (SimplexCategory.δ i) ≫ a).app Δ p.1.1,
      semiInertArrows.target.app Δ p.1.2) = _
    rw [key, e]
    rfl
  refine ⟨Edge.mk x (hend 1 A φ.src_eq) (hend 0 B φ.tgt_eq), Equiv.apply_symm_apply _ _,
    rfl, congrArg ((algebraEval q).app _) (Prod.ext
      (show SSet.yonedaEquiv a = φ.edge from Equiv.apply_symm_apply _ _) ?_)⟩
  rfl

variable [IsSymmetricMonoidal q]
  {T : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B}
  {h : (commutativeModulesOver q A : SSet.{u}) ⊗ Δ[1] ⟶ commutativeModules q}

/-- An edge out of a module over an edge of algebras that factors through an invertible one
factors through the transport along the latter. -/
theorem exists_factor_transport (hT : IsModuleTransport q f T)
    (ha : h ≫ toAlgebras q = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge)
    (hp : h ≫ toFinPointed q = fst _ _ ≫ commutativeModulesOver.proj q A)
    (h₀ : ι₀ ≫ h = (commutativeModulesOver q A).ι)
    (h₁ : ι₁ ≫ h = T ≫ (commutativeModulesOver q B).ι)
    (hi : IsInvertibleTransformation h)
    (x : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌)
    {N : (commutativeModules q) _⦋0⦌} {g : Edge A A'} {g' : Edge B A'}
    (t : Edge.CompStruct f g' g) (ν : Edge (X := commutativeModules q) x.1.1 N)
    (hνa : (toAlgebras q).app _ ν.edge = g.edge)
    (hνp : (toFinPointed q).app _ ν.edge = NFin.{u}.σ 0 (NFin.pt 1)) :
    ∃ (μ : Edge (X := commutativeModules q) x.1.1
        ((InfinityCat.fibreMap T hT.comp_proj (NFin.pt 1)).app _ x).1.1)
      (u : Edge (X := commutativeModules q)
        ((InfinityCat.fibreMap T hT.comp_proj (NFin.pt 1)).app _ x).1.1 N)
      (s : Edge.CompStruct μ u ν),
      μ.edge = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫
          (underlying (commutativeModulesOver.proj q A)).ι ▷ Δ[1] ≫ h) ∧
        InfinityCat.IsInvertibleEdge μ ∧
        (toAlgebras q).app _ u.edge = g'.edge ∧
        (toFinPointed q).app _ u.edge = NFin.{u}.σ 0 (NFin.pt 1) ∧
        (toFinPointed q).app _ s.simplex =
          NFin.{u}.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op (NFin.pt 1) := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have := innerFibration_proj q
  have : Quasicategory (commutativeModules q) := quasicategory_commutativeModules q
  have : Quasicategory (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory ((InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⊗ NFin.{u}) :=
    have := innerFibration_fst (S := (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}))
        (K := NFin.{u})
    quasicategory_of_innerFibration (fst _ NFin.{u})
  let U := (underlying (commutativeModulesOver.proj q A) : SSet.{u})
  let H : U ⊗ Δ[1] ⟶ commutativeModules q :=
    (underlying (commutativeModulesOver.proj q A)).ι ▷ Δ[1] ≫ h
  have H₀ : ι₀ ≫ H =
      (underlying (commutativeModulesOver.proj q A)).ι ≫ (commutativeModulesOver q A).ι := by
    rw [ι₀_comp_assoc, h₀]
  have H₁ : ι₁ ≫ H = InfinityCat.fibreMap T hT.comp_proj (NFin.pt 1) ≫
      (underlying (commutativeModulesOver.proj q B)).ι ≫ (commutativeModulesOver q B).ι := by
    rw [ι₁_comp_assoc, h₁]
    simp only [InfinityCat.fibreMap, Subcomplex.lift_ι_assoc, Category.assoc]
  let μ : Edge (X := commutativeModules q) x.1.1
      ((InfinityCat.fibreMap T hT.comp_proj (NFin.pt 1)).app _ x).1.1 := MapEdge.component H H₀ H₁ x
  have hμ : InfinityCat.IsInvertibleEdge μ :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hi.restrict _ x)
  have hμa : (toAlgebras q).app _ μ.edge = f.edge := by
    change (toAlgebras q).app _ (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, ha, whiskerRight_snd_assoc,
      lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  have hμp : (toFinPointed q).app _ μ.edge = NFin.{u}.σ 0 (NFin.pt 1) := by
    change (toFinPointed q).app _ (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hp, whiskerRight_fst_assoc,
      lift_fst_assoc, fibre_ι_comp, comp_const]
    rfl
  have hcc : IsCoCartesianEdge (proj q) μ.edge :=
    isCoCartesianEdge_of_isInvertibleEdge (inferInstanceAs (InnerFibration (proj q))) μ
      ((isInvertibleEdge_iff_edge μ).1 hμ)
  let τ : ((InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⊗ NFin.{u} : SSet.{u}) _⦋2⦌ :=
    (t.simplex, NFin.{u}.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op (NFin.pt 1))
  have hτ : ∀ i : Fin 3, NFin.{u}.δ i (NFin.{u}.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
      (NFin.pt 1)) = NFin.{u}.σ 0 (NFin.pt 1) := fun i =>
    (Functor.map_comp_apply _ _ _ _).symm.trans
      (congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => NFin.{u}.map g.op (NFin.pt 1)) (Subsingleton.elim _ _))
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hcc.exists_two_simplex ν.edge (ν.src_eq.trans μ.src_eq.symm) τ
    (Prod.ext (t.d₂.trans hμa.symm) ((hτ 2).trans hμp.symm))
    (Prod.ext (t.d₁.trans hνa.symm) ((hτ 1).trans hνp.symm))
  let w : Edge (X := commutativeModules q)
      ((InfinityCat.fibreMap T hT.comp_proj (NFin.pt 1)).app _ x).1.1 N :=
    Edge.mk ((commutativeModules q).δ 0 σ)
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) σ).symm.trans
        ((congrArg _ hσ₂).trans μ.tgt_eq))
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl σ).symm.trans
        ((congrArg _ hσ₁).trans ν.tgt_eq))
  refine ⟨μ, w, Edge.CompStruct.mk σ hσ₂ rfl hσ₁, rfl, hμ, ?_, ?_, congrArg Prod.snd hσ⟩
  · exact (δ_naturality_apply (toAlgebras q) 0 σ).trans
      ((congrArg (fun z => (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).δ 0 z)
        (congrArg Prod.fst hσ)).trans t.d₀)
  · exact (δ_naturality_apply (toFinPointed q) 0 σ).trans
      ((congrArg (fun z => NFin.{u}.δ 0 z) (congrArg Prod.snd hσ)).trans (hτ 0))

/-- **Transport along an invertible edge keeps underlying objects, and takes the regular module to
the regular one by the value of the edge.** -/
theorem exists_transport_forget (hT : IsModuleTransport q f T)
    (hf : (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).IsInvertibleEdge f.edge) :
    ∃ (H : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⊗ Δ[1] ⟶
        (underlying q : SSet.{u}))
      (h₀ : ι₀ ≫ H = moduleForget q A)
      (h₁ : ι₁ ≫ H = InfinityCat.fibreMap T hT.comp_proj (NFin.pt 1) ≫ moduleForget q B),
      (∀ x, InfinityCat.IsInvertibleEdge (MapEdge.component H h₀ h₁ x)) ∧
        ∃ (u : Edge ((InfinityCat.fibreMap T hT.comp_proj (NFin.pt 1)).app _ (regularModule q A))
            (regularModule q B))
          (a : Edge ((moduleForget q A).app _ (regularModule q A))
            ((moduleForget q B).app _ (regularModule q B))),
          InfinityCat.IsInvertibleEdge u ∧
            a.edge.1 = (algebraEval q).app _ (f.edge, NFin.{u}.σ 0 (NFin.pt 1)) ∧
            Nonempty (Edge.CompStruct (MapEdge.component H h₀ h₁ (regularModule q A))
              (u.map (moduleForget q B)) a) := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration q
  have : Quasicategory (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory (commutativeModules q) := quasicategory_commutativeModules q
  have := innerFibration_toAlgebras q
  have := innerFibration_overProj (q := q) B
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨h, ha, hp, k₀, k₁, hi⟩ := hT.exists_invertible hf
  let ιA := (underlying (commutativeModulesOver.proj q A)).ι
  have hq : (ιA ▷ Δ[1] ≫ h ≫ forget q) ≫ q = SSet.const (NFin.pt 1) := by
    rw [Category.assoc, Category.assoc, forget_comp_proj, hp, whiskerRight_fst_assoc]
    exact (congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)
  let H := Subcomplex.lift (ιA ▷ Δ[1] ≫ h ≫ forget q) (range_le_fibre _ _ _ hq)
  have h₀ : ι₀ ≫ H = moduleForget q A := by
    rw [← cancel_mono (underlying q).ι, Category.assoc,
      show H ≫ (underlying q).ι = _ from Subcomplex.lift_ι _ _,
      show moduleForget q A ≫ (underlying q).ι = _ from Subcomplex.lift_ι _ _, ι₀_comp_assoc,
      reassoc_of% k₀]
  have h₁ : ι₁ ≫ H = InfinityCat.fibreMap T hT.comp_proj (NFin.pt 1) ≫ moduleForget q B := by
    rw [← cancel_mono (underlying q).ι, Category.assoc, Category.assoc,
      show H ≫ (underlying q).ι = _ from Subcomplex.lift_ι _ _,
      show moduleForget q B ≫ (underlying q).ι = _ from Subcomplex.lift_ι _ _, ι₁_comp_assoc,
      reassoc_of% k₁]
    simp only [InfinityCat.fibreMap, Subcomplex.lift_ι_assoc, Category.assoc, ιA]
  have hval : ∀ x, (MapEdge.component H h₀ h₁ x).edge.1 = (forget q).app _
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ ιA ▷ Δ[1] ≫ h)) := fun x => rfl
  refine ⟨H, h₀, h₁, fun x => ?_, ?_⟩
  · obtain ⟨c, hc, hci⟩ := exists_invertible_fibre_edge (q := q) (s := NFin.pt.{u} 1)
      ((hi.restrict ιA x).map (forget q)) (by
        change q.app _ ((forget q).app _ (SSet.yonedaEquiv _)) = _
        rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc,
          Category.assoc]
        rw [Category.assoc, Category.assoc] at hq
        rw [hq, comp_const]
        rfl)
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' c)
      (Subtype.ext (hc.trans (hval x).symm)) hci
  obtain ⟨ν, hνa, hνp, hνv⟩ := exists_regularModule_edge_value q f
  obtain ⟨μ, w, s, hμe, hμ, hwa, hwp, hsp⟩ := exists_factor_transport hT ha hp k₀ k₁ hi
    (regularModule q A) (Edge.CompStruct.compId f) ν hνa hνp
  have hνi : InfinityCat.IsInvertibleEdge (ν.map (forget q)) := by
    refine isInvertibleEdge_of_edge_eq ?_
      (((isInvertibleEdge_iff_edge f).2 hf).map
        (lift (𝟙 _) (SSet.const (NFin.pt 1)) ≫ algebraEval q))
    exact Eq.trans rfl hνv.symm
  have hwi : InfinityCat.IsInvertibleEdge (w.map (forget q)) :=
    isInvertibleEdge_of_compStruct (s.map (forget q)) (hμ.map _) hνi
  have hw : InfinityCat.IsInvertibleEdge w := by
    refine (isInvertibleEdge_iff_edge w).2 ?_
    rw [← SSet.yonedaEquiv.apply_symm_apply w.edge]
    refine isInvertibleEdge_of_forget (A := B) _ ?_ ?_ ?_
    · refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hwa, Edge.id_edge]
      exact (const_app_one (A := (Δ[1] : SSet.{u})) B
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm
    · refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hwp]
      rfl
    · rw [Equiv.apply_symm_apply]
      exact (isInvertibleEdge_iff_edge _).1 hwi
  obtain ⟨e₁, he₁, he₁i⟩ := exists_invertible_fibre_edge (q := toAlgebras q) (s := B) hw hwa
  obtain ⟨e₂, he₂, he₂i⟩ := exists_invertible_fibre_edge
    (q := commutativeModulesOver.proj q B) (s := NFin.pt.{u} 1) he₁i
    ((congrArg ((toFinPointed q).app _) he₁).trans hwp)
  have he : e₂.1.1 = w.edge := (congrArg Subtype.val he₂).trans he₁
  let u' : Edge ((InfinityCat.fibreMap T hT.comp_proj (NFin.pt 1)).app _ (regularModule q A))
      (regularModule q B) := Edge.mk e₂
    (Subtype.ext (Subtype.ext ((congrArg (fun z => (commutativeModules q).δ 1 z) he).trans
      w.src_eq)))
    (Subtype.ext (Subtype.ext ((congrArg (fun z => (commutativeModules q).δ 0 z) he).trans
      w.tgt_eq)))
  let a : Edge ((moduleForget q A).app _ (regularModule q A))
      ((moduleForget q B).app _ (regularModule q B)) :=
    Edge.mk ⟨(forget q).app _ ν.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0)
        ((ConcreteCategory.congr_hom (congr_app (forget_comp_proj q) _) _).trans hνp)⟩
      (Subtype.ext ((δ_naturality_apply (forget q) 1 ν.edge).symm.trans
        (congrArg ((forget q).app _) ν.src_eq)))
      (Subtype.ext ((δ_naturality_apply (forget q) 0 ν.edge).symm.trans
        (congrArg ((forget q).app _) ν.tgt_eq)))
  refine ⟨u', a, isInvertibleEdge_of_edge_eq (f := Edge.mk' e₂) rfl he₂i, hνv, ⟨?_⟩⟩
  refine Edge.CompStruct.mk ⟨(forget q).app _ s.simplex, mem_fibre_of_app_eq _
    ((ConcreteCategory.congr_hom (congr_app (forget_comp_proj q) _) _).trans hsp)⟩
    (Subtype.ext ?_) (Subtype.ext ?_) (Subtype.ext ?_)
  · exact (δ_naturality_apply (forget q) 2 s.simplex).symm.trans
      ((congrArg ((forget q).app _) (s.d₂.trans hμe)).trans (hval _).symm)
  · exact (δ_naturality_apply (forget q) 0 s.simplex).symm.trans
      (congrArg ((forget q).app _) (s.d₀.trans he.symm))
  · exact (δ_naturality_apply (forget q) 1 s.simplex).symm.trans
      (congrArg ((forget q).app _) s.d₁)

/-- **Transport along an invertible edge takes restrictions to restrictions.** -/
theorem vertexIso_transport_restriction (hT : IsModuleTransport q f T)
    (hf : (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).IsInvertibleEdge f.edge)
    {g : Edge A A'} {g' : Edge B A'} (t : Edge.CompStruct f g' g)
    {R : (underlying (commutativeModulesOver.proj q A') : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)}
    {R' : (underlying (commutativeModulesOver.proj q A') : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q B)}
    (hR : IsModuleRestriction q g R) (hR' : IsModuleRestriction q g' R')
    (M : (underlying (commutativeModulesOver.proj q A') : SSet.{u}) _⦋0⦌) :
    SSet.VertexIso (underlying (commutativeModulesOver.proj q B) : SSet.{u})
      ((InfinityCat.fibreMap T hT.comp_proj (NFin.pt 1)).app _ (R.app _ M)) (R'.app _ M) := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration q
  obtain ⟨h, ha, hp, h₀, h₁, hi⟩ := hT.exists_invertible hf
  obtain ⟨ν, hνa, hνp, hν⟩ := hR.exists_edge M
  obtain ⟨μ, w, s, -, hμ, hwa, hwp, -⟩ := exists_factor_transport hT ha hp h₀ h₁ hi (R.app _ M) t
    ν hνa hνp
  obtain ⟨i⟩ := hR'.vertexIso_app_of_edge w hwa hwp
    (isInvertibleEdge_of_compStruct (s.map (forget q)) (hμ.map _) hν)
  exact ⟨i.symm⟩

end FieldTheoryResults.SurfaceTFT
