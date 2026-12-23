import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.OverSliceColimit
import Canon.Bridge.Proofs.InfinityCat.SlimSlice.Lift

/-!
# Strongly initial vertices of the slim slice give colimit cocones

A boundary in the alternative slice under a diagram in a quasicategory whose first vertex is a
collapse moves, simplex by simplex and by homotopies that keep both ends of its cylinder, to the
collapse of a boundary in the slim slice.  Fillers move back along such homotopies.  So a strongly
initial vertex of the slim slice collapses to a colimit cocone.

## Main results

* `InfinityCat.slimSlice.isStronglyInitial_collapseMap`
* `InfinityCat.slimSlice.exists_isColimitCocone`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open CylinderHomotopy

variable {K Y : SSet.{u}} {p : K ⟶ Y}

/-- A simplex of the alternative slice is given by its cylinder and its apex map. -/
theorem altSlice.yonedaEquiv_symm_eq_lift {n : ℕ} (w : (altSlice p) _⦋n⦌) :
    SSet.yonedaEquiv.symm w = altSlice.lift w.1.1 w.1.2 w.2.1 w.2.2 := by
  refine SSet.yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply]
  have e : (SSet.yonedaEquiv (X := (Δ[n] : SSet.{u})) (n := ⦋n⦌)).symm
      (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = 𝟙 _ :=
    (Equiv.symm_apply_eq _).2 rfl
  refine altSlice.obj_ext ?_ ?_
  · show w.1.1 = ((K ◁ (SSet.yonedaEquiv (X := (Δ[n] : SSet.{u})) (n := ⦋n⦌)).symm
      (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) ▷ Δ[1]) ≫ w.1.1
    rw [e, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
  · show w.1.2 = (SSet.yonedaEquiv (X := (Δ[n] : SSet.{u})) (n := ⦋n⦌)).symm
      (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) ≫ w.1.2
    rw [e, Category.id_comp]

namespace CylinderHomotopy

variable {B : SSet.{u}}

/-- The constant simplices of the interval lie in its boundary. -/
theorem endSimplex_mem_boundary (d : SimplexCategoryᵒᵖ) (j : Fin 2) :
    endSimplex d j ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d :=
  (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])

/-- Cylinders related by a chain of homotopies agree at both ends. -/
theorem comp_ends_eq_of_eqvGen {G G' : (K ⊗ B) ⊗ Δ[1] ⟶ Y}
    (h : Relation.EqvGen (RelStep (⊥ : B.Subcomplex)) G G') :
    ι₀ ≫ G = ι₀ ≫ G' ∧ ι₁ ≫ G = ι₁ ≫ G' := by
  induction h with
  | rel G G' h =>
    constructor
    · exact SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun q ↦ (h.eq_on _
        ((mem_fixedPart_iff _).2 (Or.inl (endSimplex_mem_boundary d 0)))).symm
    · exact SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun q ↦ (h.eq_on _
        ((mem_fixedPart_iff _).2 (Or.inl (endSimplex_mem_boundary d 1)))).symm
  | refl => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

/-- A homotopy on a simplex constant on its boundary, one end of which is the restriction of a
cylinder, moves the cylinder to one restricting to the other end and to itself elsewhere. -/
theorem exists_move [Quasicategory Y] (C : B.Subcomplex) {n : ℕ} {x : B _⦋n⦌}
    (hx : x ∈ B.nonDegenerate n) (hxC : x ∉ C.obj _)
    (hβ : Subcomplex.range (∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x) ≤ C)
    (G : (K ⊗ B) ⊗ Δ[1] ⟶ Y) (S : Δ[1] ⊗ ((K ⊗ Δ[n]) ⊗ Δ[1]) ⟶ Y)
    (N : (K ⊗ Δ[n]) ⊗ Δ[1] ⟶ Y) (hS : IsConstantOn S (fixedPart K ∂Δ[n]) N) (i j : Fin 2)
    (hij : i ≠ j)
    (hi : HomInitial.endMap i _ ≫ S = (K ◁ SSet.yonedaEquiv.symm x) ▷ Δ[1] ≫ G) :
    ∃ G' : (K ⊗ B) ⊗ Δ[1] ⟶ Y, Relation.EqvGen (RelStep (⊥ : B.Subcomplex)) G G' ∧
      (K ◁ C.ι) ▷ Δ[1] ≫ G' = (K ◁ C.ι) ▷ Δ[1] ≫ G ∧
      (K ◁ SSet.yonedaEquiv.symm x) ▷ Δ[1] ≫ G' = HomInitial.endMap j _ ≫ S := by
  obtain ⟨H, hfix, hon⟩ := exists_homotopy_on_union C hx hxC hβ G S N hS fun d y hy ↦
    (hS d _ y hy).symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hi d) y)
  let U : B.Subcomplex := C ⊔ Subcomplex.ofSimplex x
  let x' : Δ[n] ⟶ (U : SSet.{u}) :=
    SSet.yonedaEquiv.symm ⟨x, Or.inr (Subcomplex.mem_ofSimplex_obj x)⟩
  have hxι : x' ≫ U.ι = SSet.yonedaEquiv.symm x := yonedaEquiv_symm_comp_ι _ _
  obtain ⟨H', hres, hend, hconst⟩ := exists_extension U i H G (by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    by_cases hz : z.1.2.1 ∈ C.obj d
    · exact hfix d _ z (Or.inr hz)
    · obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff x _).1 (z.1.2.2.resolve_left hz)
      have he : z = ((z.1.1, x'.app d (stdSimplex.objEquiv.symm φ)), z.2) :=
        Prod.ext (Prod.ext rfl (Subtype.ext ((congrArg Subtype.val
          (SSet.yonedaEquiv_symm_app_objEquiv_symm _ φ)).trans hφ).symm)) rfl
      rw [he]
      let q : ((K ⊗ Δ[n]) ⊗ Δ[1]).obj d := ((z.1.1, stdSimplex.objEquiv.symm φ), z.2)
      refine (hon d _ q).trans ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hi d) q).trans ?_
      exact congrArg (fun b ↦ G.app d ((z.1.1, b), z.2))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hxι d) (stdSimplex.objEquiv.symm φ)).symm)
    fun d e z hz ↦ hfix d e z (Or.inl hz)
  refine ⟨HomInitial.endMap j _ ≫ H', ?_, ?_, ?_⟩
  · have hG : ∀ d z, z ∈ (fixedPart K (⊥ : B.Subcomplex)).obj d →
        (HomInitial.endMap j _ ≫ H').app d z = G.app d z := fun d z hz ↦ hconst d _ z hz
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
    · exact .rel _ _ ⟨H', hend, rfl, hconst⟩
    · exact .symm _ _ (.rel _ _
        ⟨H', rfl, hend, fun d e z hz ↦ (hconst d e z hz).trans (hG d z hz).symm⟩)
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hres d)
      ((endSimplex d j, ((z.1.1, (⟨z.1.2.1, Or.inl z.1.2.2⟩ : (U : SSet.{u}).obj d)), z.2)) :
        (Δ[1] ⊗ ((K ⊗ (U : SSet.{u})) ⊗ Δ[1])).obj d)).trans ?_
    exact hfix d _ _ (Or.inr z.1.2.2)
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine Eq.trans (congrArg (fun b ↦ (HomInitial.endMap j _ ≫ H').app d ((z.1.1, b), z.2))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hxι d) z.1.2).symm) ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hres d)
      ((endSimplex d j, ((z.1.1, x'.app d z.1.2), z.2)) :
        (Δ[1] ⊗ ((K ⊗ (U : SSet.{u})) ⊗ Δ[1])).obj d)).trans ?_
    exact hon d _ z

/-- Fillers move along chains of homotopies that keep both ends. -/
theorem exists_extension_of_eqvGen [Quasicategory Y] (D : B.Subcomplex)
    {G G' : (K ⊗ (D : SSet.{u})) ⊗ Δ[1] ⟶ Y}
    (h : Relation.EqvGen (RelStep (⊥ : (D : SSet.{u}).Subcomplex)) G G') :
    (∀ w : (K ⊗ B) ⊗ Δ[1] ⟶ Y, (K ◁ D.ι) ▷ Δ[1] ≫ w = G →
      ∃ w', (K ◁ D.ι) ▷ Δ[1] ≫ w' = G' ∧ ι₀ ≫ w' = ι₀ ≫ w ∧ ι₁ ≫ w' = ι₁ ≫ w) ∧
    (∀ w : (K ⊗ B) ⊗ Δ[1] ⟶ Y, (K ◁ D.ι) ▷ Δ[1] ≫ w = G' →
      ∃ w', (K ◁ D.ι) ▷ Δ[1] ≫ w' = G ∧ ι₀ ≫ w' = ι₀ ≫ w ∧ ι₁ ≫ w' = ι₁ ≫ w) := by
  induction h with
  | refl => exact ⟨fun w hw ↦ ⟨w, hw, rfl, rfl⟩, fun w hw ↦ ⟨w, hw, rfl, rfl⟩⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih ih' =>
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · obtain ⟨w₁, h₁, e₀, e₁⟩ := ih.1 w hw
      obtain ⟨w₂, h₂, f₀, f₁⟩ := ih'.1 w₁ h₁
      exact ⟨w₂, h₂, f₀.trans e₀, f₁.trans e₁⟩
    · obtain ⟨w₁, h₁, e₀, e₁⟩ := ih'.2 w hw
      obtain ⟨w₂, h₂, f₀, f₁⟩ := ih.2 w₁ h₁
      exact ⟨w₂, h₂, f₀.trans e₀, f₁.trans e₁⟩
  | rel G G' h =>
    obtain ⟨H, e₀, e₁, hc⟩ := h
    have key : ∀ (i j : Fin 2) (w : (K ⊗ B) ⊗ Δ[1] ⟶ Y),
        HomInitial.endMap i _ ≫ H = (K ◁ D.ι) ▷ Δ[1] ≫ w →
          ∃ w', (K ◁ D.ι) ▷ Δ[1] ≫ w' = HomInitial.endMap j _ ≫ H ∧
            ι₀ ≫ w' = ι₀ ≫ w ∧ ι₁ ≫ w' = ι₁ ≫ w := fun i j w hw ↦ by
      obtain ⟨H', hres, hend, hconst⟩ := exists_extension D i H w hw fun d e x hx ↦
        (hc d e x ((mem_fixedPart_iff _).2 (Or.inl hx))).trans
          ((hc d (endSimplex d i) x ((mem_fixedPart_iff _).2 (Or.inl hx))).symm.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app hw d) x))
      refine ⟨HomInitial.endMap j _ ≫ H', ?_, ?_, ?_⟩
      · exact SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
          ConcreteCategory.congr_hom (NatTrans.congr_app hres d)
            ((endSimplex d j, z) : (Δ[1] ⊗ ((K ⊗ (D : SSet.{u})) ⊗ Δ[1])).obj d)
      · exact SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun q ↦ hconst d _ _
          ((mem_fixedPart_iff _).2 (Or.inl (endSimplex_mem_boundary d 0)))
      · exact SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun q ↦ hconst d _ _
          ((mem_fixedPart_iff _).2 (Or.inl (endSimplex_mem_boundary d 1)))
    exact ⟨fun w hw ↦ by rw [← e₁]; exact key 0 1 w (e₀.trans hw.symm),
      fun w hw ↦ by rw [← e₀]; exact key 1 0 w (e₁.trans hw.symm)⟩

end CylinderHomotopy

namespace slimSlice

variable {L : SSet.{u}}

/-- Maps out of the union of a subcomplex and a simplex are determined on both. -/
theorem hom_ext_union {Z : SSet.{u}} (C : L.Subcomplex) {n : ℕ} (x : L _⦋n⦌)
    {f g : ((C ⊔ Subcomplex.ofSimplex x : L.Subcomplex) : SSet.{u}) ⟶ Z}
    (hC : Subcomplex.homOfLE (le_sup_left : C ≤ C ⊔ Subcomplex.ofSimplex x) ≫ f =
      Subcomplex.homOfLE (le_sup_left : C ≤ C ⊔ Subcomplex.ofSimplex x) ≫ g)
    (hx : SSet.yonedaEquiv.symm (⟨x, Or.inr (Subcomplex.mem_ofSimplex_obj x)⟩ :
        ((C ⊔ Subcomplex.ofSimplex x : L.Subcomplex) : SSet.{u}) _⦋n⦌) ≫ f =
      SSet.yonedaEquiv.symm (⟨x, Or.inr (Subcomplex.mem_ofSimplex_obj x)⟩ :
        ((C ⊔ Subcomplex.ofSimplex x : L.Subcomplex) : SSet.{u}) _⦋n⦌) ≫ g) : f = g := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  obtain hz | hz := z.2
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hC d) ⟨z.1, hz⟩
  · obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff x _).1 hz
    have e : z = (SSet.yonedaEquiv.symm (⟨x, Or.inr (Subcomplex.mem_ofSimplex_obj x)⟩ :
        ((C ⊔ Subcomplex.ofSimplex x : L.Subcomplex) : SSet.{u}) _⦋n⦌)).app d
          (stdSimplex.objEquiv.symm φ) :=
      Subtype.ext ((congrArg Subtype.val (SSet.yonedaEquiv_symm_app_objEquiv_symm _ φ)).trans hφ).symm
    rw [e]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hx d) (stdSimplex.objEquiv.symm φ)

/-- A slim part of a map to the alternative slice grows by one simplex with slim boundary, up to
homotopies of the cylinder that keep both ends. -/
theorem exists_slim_step [Quasicategory Y] (C : L.Subcomplex) {n : ℕ} {x : L _⦋n⦌}
    (hx : x ∈ L.nonDegenerate n) (hxC : x ∉ C.obj _)
    (hβ : Subcomplex.range (∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x) ≤ C)
    (G : (K ⊗ L) ⊗ Δ[1] ⟶ Y) (v : L ⟶ Y) (h₀ : ι₀ ≫ G = fst K _ ≫ p)
    (h₁ : ι₁ ≫ G = snd K _ ≫ v) (s : (C : SSet.{u}) ⟶ slimSlice p)
    (hs : s ≫ collapseMap p = C.ι ≫ altSlice.lift G v h₀ h₁) :
    ∃ (G' : (K ⊗ L) ⊗ Δ[1] ⟶ Y) (h₀' : ι₀ ≫ G' = fst K _ ≫ p) (h₁' : ι₁ ≫ G' = snd K _ ≫ v)
      (s' : ((C ⊔ Subcomplex.ofSimplex x : L.Subcomplex) : SSet.{u}) ⟶ slimSlice p),
      Relation.EqvGen (RelStep (⊥ : L.Subcomplex)) G G' ∧
      Subcomplex.homOfLE (le_sup_left : C ≤ C ⊔ Subcomplex.ofSimplex x) ≫ s' = s ∧
      s' ≫ collapseMap p = (C ⊔ Subcomplex.ofSimplex x).ι ≫ altSlice.lift G' v h₀' h₁' := by
  let xm : Δ[n] ⟶ L := SSet.yonedaEquiv.symm x
  let β : (∂Δ[n] : SSet.{u}) ⟶ (C : SSet.{u}) := Subcomplex.lift _ hβ
  have hβι : β ≫ C.ι = ∂Δ[n].ι ≫ xm := Subcomplex.lift_ι _ _
  obtain ⟨y, hy, hv, M, ⟨S₁, hS₁, hS₁', hc₁⟩, ⟨S₂, hS₂, hS₂', hc₂⟩⟩ :=
    exists_lift (β ≫ s) ((K ◁ xm) ▷ Δ[1] ≫ G) (xm ≫ v)
      (by rw [ι₀_comp_assoc, h₀, whiskerLeft_fst_assoc])
      (by rw [ι₁_comp_assoc, h₁, whiskerLeft_snd_assoc])
      (by rw [Category.assoc, hs, ← Category.assoc, hβι, Category.assoc, altSlice.comp_lift xm])
  obtain ⟨G₁, hG₁, hC₁, hx₁⟩ :=
    exists_move C hx hxC hβ G S₁ _ hc₁ 0 1 (by decide) hS₁
  obtain ⟨G₂, hG₂, hC₂, hx₂⟩ :=
    exists_move C hx hxC hβ G₁ S₂ _ hc₂ 1 0 (by decide) (hS₂'.trans (hx₁.trans hS₁').symm)
  have hGG : Relation.EqvGen (RelStep (⊥ : L.Subcomplex)) G G₂ := hG₁.trans _ _ _ hG₂
  have hends := comp_ends_eq_of_eqvGen hGG
  obtain ⟨s', hs', hy'⟩ := (isSheafOnSimplices_yoneda (slimSlice p)).exists_glue_simplex C hx hxC β
    hβι s (SSet.yonedaEquiv.symm y) hy
  refine ⟨G₂, hends.1.symm.trans h₀, hends.2.symm.trans h₁, s', hGG, hs',
    hom_ext_union C x ?_ ?_⟩
  · refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ collapseMap p) hs').trans hs)).trans ?_
    rw [← Category.assoc, Subcomplex.homOfLE_ι, altSlice.comp_lift, altSlice.comp_lift]
    congr 1
    exact (hC₂.trans hC₁).symm
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ collapseMap p) hy')).trans ?_
    erw [← Category.assoc, yonedaEquiv_symm_comp_ι, SSet.yonedaEquiv_symm_comp,
      altSlice.yonedaEquiv_symm_eq_lift, altSlice.comp_lift]
    congr 1
    exact (hx₂.trans hS₂).symm

variable [Quasicategory Y]

/-- A strongly initial vertex of the slim slice collapses to a strongly initial vertex. -/
theorem isStronglyInitial_collapseMap {c : (slimSlice p) _⦋0⦌} (hc : IsStronglyInitial c) :
    IsStronglyInitial ((collapseMap p).app _ c) := by
  intro n σ hσ
  obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq σ
  let L : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let v₀ : L _⦋0⦌ := boundaryVertex n 0
  let good : L.Subcomplex → Prop := fun C ↦
    ∃ (hv₀ : v₀ ∈ C.obj _) (G' : (K ⊗ L) ⊗ Δ[1] ⟶ Y) (h₀' : ι₀ ≫ G' = fst K _ ≫ p)
      (h₁' : ι₁ ≫ G' = snd K _ ≫ v) (s : (C : SSet.{u}) ⟶ slimSlice p),
      Relation.EqvGen (RelStep (⊥ : L.Subcomplex)) G G' ∧
      s.app _ ⟨v₀, hv₀⟩ = c ∧ s ≫ collapseMap p = C.ι ≫ altSlice.lift G' v h₀' h₁'
  have hgood : good (Subcomplex.ofSimplex v₀) := by
    refine ⟨Subcomplex.mem_ofSimplex_obj _, G, h₀, h₁, SSet.const c, .refl _, ?_, ?_⟩
    · show (slimSlice p).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op c = c
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id]
      exact (slimSlice p).map_id_apply _ c
    · rw [SSet.const_comp, ← hσ]
      refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff v₀ _).1 z.2
      generalize altSlice.lift G v h₀ h₁ = F
      show (altSlice p).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (F.app _ v₀) = F.app d z.1
      rw [← NatTrans.naturality_apply F, ← hφ]
      exact congrArg (fun f ↦ F.app d (L.map f v₀)) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
  have hfin : Finite L.Subcomplex := by
    refine Finite.of_injective (fun (C : L.Subcomplex) (d : Fin (n + 1)) ↦ C.obj (op ⦋(d : ℕ)⦌))
      fun C D h ↦ ?_
    have key : ∀ {C D : L.Subcomplex}, (∀ d : Fin (n + 1),
        C.obj (op ⦋(d : ℕ)⦌) = D.obj (op ⦋(d : ℕ)⦌)) → C ≤ D := fun h ↦ by
      rw [Subcomplex.le_iff_contains_nonDegenerate]
      intro m y hy
      by_cases hm : m < n + 1
      · exact (Set.ext_iff.1 (h ⟨m, hm⟩) _).1 hy
      · exact absurd y.2 (Set.eq_empty_iff_forall_notMem.1
          (L.nonDegenerate_eq_empty_of_hasDimensionLT (n + 1) m (by omega)) _)
    exact le_antisymm (key fun d ↦ congrFun h d) (key fun d ↦ (congrFun h d).symm)
  obtain ⟨C, hC⟩ := Set.Finite.exists_maximal (Set.toFinite {C | good C}) ⟨_, hgood⟩
  obtain ⟨hv₀, G', h₀', h₁', s, hGG, hsc, hs⟩ := hC.1
  have htop : C = ⊤ := by
    classical
    by_contra hne
    have hex : ∃ m, ∃ x ∈ L.nonDegenerate m, x ∉ C.obj (op ⦋m⦌) := by
      by_contra h
      push Not at h
      exact hne ((Subcomplex.eq_top_iff_contains_nonDegenerate C).2 fun m x hx ↦ h m x hx)
    obtain ⟨x, hx, hxC⟩ := Nat.find_spec hex
    have hlow : ∀ m < Nat.find hex, ∀ y : L _⦋m⦌, y ∈ C.obj _ := fun m hm y ↦ by
      obtain ⟨k, f, hf, z, rfl⟩ := L.exists_nonDegenerate y
      refine C.map f.op ?_
      by_contra hz
      exact absurd (Nat.find_min' hex ⟨z.1, z.2, hz⟩)
        (not_le.2 (lt_of_le_of_lt (SimplexCategory.len_le_of_epi f) hm))
    have hβ : Subcomplex.range (∂Δ[Nat.find hex].ι ≫ SSet.yonedaEquiv.symm x) ≤ C := by
      rw [Subcomplex.le_iff_contains_nonDegenerate]
      intro m y hy
      obtain ⟨z, hz⟩ := hy
      by_cases hm : m < Nat.find hex
      · exact hlow m hm _
      · have hz' : z ∈ (∂Δ[Nat.find hex] : SSet.{u}).degenerate m := by
          rw [degenerate_eq_univ_of_hasDimensionLT (∂Δ[Nat.find hex] : SSet.{u})
            (Nat.find hex) m (by omega)]
          trivial
        exact absurd (hz ▸ degenerate_app_apply hz' _)
          ((mem_nonDegenerate_iff_notMem_degenerate L y.1).1 y.2)
    obtain ⟨G'', h₀'', h₁'', s', hGG', hs', hcomp⟩ :=
      exists_slim_step C hx hxC hβ G' v h₀' h₁' s hs
    refine hxC (hC.2 (y := C ⊔ Subcomplex.ofSimplex x) ⟨Or.inl hv₀, G'', h₀'', h₁'', s',
      hGG.trans _ _ _ hGG', ?_, hcomp⟩ le_sup_left _ (Or.inr (Subcomplex.mem_ofSimplex_obj x)))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hs' _) ⟨v₀, hv₀⟩).trans hsc
  subst htop
  obtain ⟨τ, hτ⟩ := hc n ((Subcomplex.topIso L).inv ≫ s) hsc
  obtain ⟨w, V, hw₀, hw₁, hlift⟩ := altSlice.exists_lift_eq (τ ≫ collapseMap p)
  have he : ∂Δ[n + 1].ι ≫ altSlice.lift w V hw₀ hw₁ = altSlice.lift G' v h₀' h₁' := by
    rw [hlift, ← Category.assoc, hτ, Category.assoc, hs, ← Category.assoc]
    exact (congrArg (· ≫ _) (Subcomplex.topIso L).inv_hom_id).trans (Category.id_comp _)
  rw [altSlice.comp_lift] at he
  obtain ⟨hw, hV⟩ := altSlice.eq_of_lift_eq he
  obtain ⟨w', hw', e₀, e₁⟩ := (exists_extension_of_eqvGen ∂Δ[n + 1] hGG).2 w hw
  refine ⟨altSlice.lift w' V (e₀.trans hw₀) (e₁.trans hw₁), ?_⟩
  rw [altSlice.comp_lift]
  congr 1

/-- A strongly initial vertex of the slim slice gives a colimit cocone. -/
theorem exists_isColimitCocone {c : (slimSlice p) _⦋0⦌} (hc : IsStronglyInitial c) :
    ∃ h : K ⊗ Δ[1] ⟶ Y, ι₀ ≫ h = p ∧ IsColimitCocone h (apex c) ∧
      (fst K Δ[0] ▷ Δ[1]) ≫ h = cylinderMap c := by
  obtain ⟨h, x, hp, hx, he⟩ := altSlice.exists_eq_coconeVertexOf ((collapseMap p).app _ c)
  have ha : x = apex c := by
    refine ((SSet.yonedaEquiv_const x).symm.trans ?_).trans (SSet.yonedaEquiv.apply_symm_apply _)
    exact congrArg SSet.yonedaEquiv (congrArg (fun w ↦ w.1.2) he).symm
  subst ha
  refine ⟨h, hp, ?_, (congrArg (fun w ↦ w.1.1) he).symm⟩
  rw [isColimitCocone_iff_isStronglyInitial_coconeVertexOf h _ hp hx, ← he]
  exact isStronglyInitial_collapseMap hc

end slimSlice

end InfinityCat
