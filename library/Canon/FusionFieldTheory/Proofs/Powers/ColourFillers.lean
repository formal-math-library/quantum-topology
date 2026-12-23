/-
Homotopy fibres without higher homotopy.
-/
import Canon.FusionFieldTheory.Proofs.Powers.ColourSequence
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Truncated

/-!
# Homotopy fibres without higher homotopy

A map of Kan complexes whose source is connected, whose source and target fill the boundaries of
simplices of dimension at least four, and which kills no loop of loops at a point, has homotopy
fibres that fill the boundaries of simplices of dimension at least three: a sphere is homotopic
to one with all faces but one constant, and that face gives a loop of loops.

## Main results

* `FusionFieldTheory.exists_filler_of_null_image`: spheres with null image are null.
* `FusionFieldTheory.exists_filler_hoFiber`: **the fibres fill.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HigherCat HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

attribute [local instance 1100] FunctorToTypes.monoidalClosed

variable {X : SSet.{0}} [SSet.KanComplex X]

/-- A map on the boundary homotopic on a part of it to another map there extends that map, and
fills when the first does. -/
theorem exists_boundary_homotopic {m : ℕ} {A : SSet.{0}} (i : A ⟶ (∂Δ[m] : SSet.{0})) [Mono i]
    (H : A ⊗ Δ[1] ⟶ X) (e e' : Fin 2) (a : (∂Δ[m] : SSet.{0}) ⟶ X)
    (h : lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) ≫ H = i ≫ a) :
    ∃ a' : (∂Δ[m] : SSet.{0}) ⟶ X,
      i ≫ a' = lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e')) ≫ H ∧
      ∀ {Y : SSet.{0}} [SSet.KanComplex Y] (f : X ⟶ Y),
        (∃ b, ∂Δ[m].ι ≫ b = a ≫ f) ↔ ∃ b, ∂Δ[m].ι ≫ b = a' ≫ f := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{0}) i (Λ[1, e].ι)
  have w : i ▷ (Λ[1, e] : SSet.{0}) ≫ fst _ _ ≫ a = A ◁ Λ[1, e].ι ≫ H := by
    rw [← fst_comp_lift_id_const_eq_whiskerLeft_hornOne_ι, Category.assoc, h,
      whiskerRight_fst_assoc]
  let top : sq.pt ⟶ X := sq.isPushout.desc (fst _ _ ≫ a) H w
  obtain ⟨G, hG⟩ := exists_extension_of_anodyneExtensions
    (SSet.anodyneExtensions_pushoutObjObjι sq (SSet.anodyneExtensions.horn_ι e)) top
  have hr : i ▷ Δ[1] ≫ G = H := by
    have h := congrArg (sq.inr ≫ ·) hG
    simp only [Functor.PushoutObjObj.inr_ι_assoc] at h
    exact h.trans (sq.isPushout.inr_desc _ _ _)
  have hl : (∂Δ[m] : SSet.{0}) ◁ Λ[1, e].ι ≫ G = fst _ _ ≫ a := by
    have h := congrArg (sq.inl ≫ ·) hG
    simp only [Functor.PushoutObjObj.inl_ι_assoc] at h
    exact h.trans (sq.isPushout.inl_desc _ _ _)
  have h₀ : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) ≫ G = a := by
    rw [← fst_comp_lift_id_const_eq_whiskerLeft_hornOne_ι, Category.assoc] at hl
    have : Epi (fst (∂Δ[m] : SSet.{0}) (Λ[1, e] : SSet.{0})) := by
      obtain ⟨c, hc⟩ := exists_comp_hornOne_ι_eq_const (∂Δ[m] : SSet.{0}) e
      exact (SplitEpi.mk (lift (𝟙 _) c) (lift_fst _ _)).epi
    exact (cancel_epi (fst _ _)).1 hl
  refine ⟨lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e')) ≫ G, ?_, ?_⟩
  · have he : i ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e')) =
        lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e')) ≫ i ▷ Δ[1] := by
      ext : 1 <;> simp [SSet.comp_const]
    rw [reassoc_of% he, hr]
  · intro Y _ f
    constructor <;> rintro ⟨b, hb⟩
    · obtain ⟨b', hb'⟩ := exists_comp_eq_of_cylinder _ (G ≫ f) e e' b
        (by rw [reassoc_of% h₀, hb])
      exact ⟨b', hb'.trans (Category.assoc _ _ _).symm⟩
    · obtain ⟨b', hb'⟩ := exists_comp_eq_of_cylinder _ (G ≫ f) e' e b
        ((Category.assoc _ _ _).symm.trans hb.symm)
      exact ⟨b', hb'.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) h₀))⟩

/-- In a connected Kan complex a sphere is homotopic to one with all faces but one constant. -/
theorem exists_boundary_based (s : X _⦋0⦌) (hX : ∀ x, SSet.π₀.mk x = SSet.π₀.mk s)
    (a : (∂Δ[3] : SSet.{0}) ⟶ X) :
    ∃ a' : (∂Δ[3] : SSet.{0}) ⟶ X, (∀ j, j ≠ 2 → SSet.boundary.ι j ≫ a' = SSet.const s) ∧
      ∀ {Y : SSet.{0}} [SSet.KanComplex Y] (f : X ⟶ Y),
        (∃ b, ∂Δ[3].ι ≫ b = a ≫ f) ↔ ∃ b, ∂Δ[3].ι ≫ b = a' ≫ f := by
  let i : (Λ[3, 2] : SSet.{0}) ⟶ (∂Δ[3] : SSet.{0}) :=
    SSet.Subcomplex.homOfLE fun _ _ hx hs ↦
    (SSet.mem_horn_iff _ _).1 hx (Set.eq_univ_iff_forall.2 fun b ↦ Or.inl (hs b))
  have : Mono i := mono_of_mono_fac (SSet.Subcomplex.homOfLE_ι _)
  obtain ⟨σ, hσ⟩ := exists_extension_of_anodyneExtensions
    (SSet.anodyneExtensions.horn_ι (2 : Fin 4)) (i ≫ a)
  let v : X _⦋0⦌ := σ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
  let H : (Λ[3, 2] : SSet.{0}) ⊗ Δ[1] ⟶ X := lift (fst _ _ ≫ Λ[3, 2].ι)
    (snd _ _) ≫ Canon.simplexContraction 3 ≫ σ
  have e₀ : lift (𝟙 (Δ[3] : SSet.{0})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
      Canon.simplexContraction 3 = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
    apply SSet.hom_ext; intro l; ext x; apply SSet.stdSimplex.objEquiv.injective; ext k; rfl
  have e₁ : lift (𝟙 (Δ[3] : SSet.{0})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
      Canon.simplexContraction 3 = 𝟙 _ := by
    apply SSet.hom_ext; intro l; ext x; apply SSet.stdSimplex.objEquiv.injective; ext k; rfl
  have hH₁ : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H = i ≫ a := by
    have : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
        lift (fst _ _ ≫ Λ[3, 2].ι) (snd (Λ[3, 2] : SSet.{0}) Δ[1]) =
        Λ[3, 2].ι ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
      ext : 1 <;> simp [SSet.comp_const]
    rw [reassoc_of% this, reassoc_of% e₁]
    exact hσ
  have hH₀ : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H = SSet.const v := by
    have : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
        lift (fst _ _ ≫ Λ[3, 2].ι) (snd (Λ[3, 2] : SSet.{0}) Δ[1]) =
        Λ[3, 2].ι ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
      ext : 1 <;> simp [SSet.comp_const]
    rw [reassoc_of% this, reassoc_of% e₀, SSet.const_comp, SSet.comp_const]
  -- run the contraction backwards
  obtain ⟨a₁, ha₁', hiff₁⟩ := exists_boundary_homotopic i H 1 0 a hH₁
  have ha₁ := ha₁'.trans hH₀
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq _ (hX v)
  let G : (Λ[3, 2] : SSet.{0}) ⊗ Δ[1] ⟶ X := snd _ _ ≫ SSet.yonedaEquiv.symm E.edge
  have hG : ∀ e : Fin 2, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) ≫ G =
      SSet.const ((SSet.yonedaEquiv.symm E.edge).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm e)) := fun e ↦ by
    rw [lift_snd_assoc, SSet.const_comp]
  have hE : ∀ e : Fin 2, intervalVertex e ≫ SSet.yonedaEquiv.symm E.edge =
      SSet.const ((SSet.yonedaEquiv.symm E.edge).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm e)) := fun e ↦ SSet.const_comp _ _
  obtain ⟨a₂, ha₂, hiff₂⟩ := exists_boundary_homotopic i G 0 1 a₁ (by
    rw [hG, ha₁]
    refine congrArg SSet.const (eq_of_const_eq ?_)
    rw [← hE 0, intervalVertex_zero_comp_edge])
  refine ⟨a₂, fun j hj ↦ ?_, fun f ↦ (hiff₁ f).trans (hiff₂ f)⟩
  rw [show SSet.boundary.ι j = SSet.horn.ι (2 : Fin 4) j hj ≫ i from (cancel_mono ∂Δ[3].ι).1 (by
    rw [Category.assoc, SSet.boundary.ι_ι]
    exact (SSet.horn.ι_ι _ j hj).symm),
    Category.assoc, ha₂, hG, SSet.comp_const]
  refine congrArg SSet.const (eq_of_const_eq ?_)
  rw [← hE 1, intervalVertex_one_comp_edge]

/-- The vertices of the tetrahedron on the prism over the square of a face. -/
def prismVertex (x r v : Fin 2) : Fin 4 :=
  if r = 1 then 3 else if v = 1 then 2 else if x = 1 then 1 else 0

/-- The vertices are monotone. -/
theorem prismVertex_mono {x x' r r' v v' : Fin 2} (hx : x ≤ x') (hr : r ≤ r') (hv : v ≤ v') :
    prismVertex x r v ≤ prismVertex x' r' v' := by
  revert hx hr hv
  revert x x' r r' v v'
  decide

/-- The prism over the square of a face onto the tetrahedron. -/
def prismMap : (Δ[1] : SSet.{0}) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ Δ[3] where
  app _ := ↾fun y ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun j ↦ prismVertex ((SSet.stdSimplex.objEquiv y.2.1).toOrderHom j)
        ((SSet.stdSimplex.objEquiv y.1).toOrderHom j)
        ((SSet.stdSimplex.objEquiv y.2.2).toOrderHom j),
      fun _ _ h ↦ prismVertex_mono ((SSet.stdSimplex.objEquiv y.2.1).toOrderHom.monotone h)
        ((SSet.stdSimplex.objEquiv y.1).toOrderHom.monotone h)
        ((SSet.stdSimplex.objEquiv y.2.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

/-- A simplex of a face of the tetrahedron goes to the value of a map which is constant there. -/
theorem app_eq_of_face {Y : SSet.{0}} {Ω : Δ[3] ⟶ Y} {y : Y _⦋0⦌} {j : Fin 4}
    (h : SSet.stdSimplex.δ j ≫ Ω = SSet.const y) {A : SSet.{0}} (κ : A ⟶ Δ[3])
    (hκ : ∀ (l : SimplexCategoryᵒᵖ) (x : A.obj l) k, SSet.stdSimplex.asOrderHom (κ.app l x) k ≠ j) :
    κ ≫ Ω = SSet.const y := by
  ext l x
  choose g hg using fun k ↦ Fin.exists_succAbove_eq (hκ l x k)
  obtain ⟨z, hz⟩ : ∃ z, (SSet.stdSimplex.δ j : Δ[2] ⟶ (Δ[3] : SSet.{0})).app l z = κ.app l x := by
    refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨g, fun k k' hk ↦ ?_⟩), ?_⟩
    · refine (Fin.strictMono_succAbove j).le_iff_le.1 ?_
      rw [hg, hg]
      exact (SSet.stdSimplex.asOrderHom (κ.app l x)).monotone hk
    · apply SSet.stdSimplex.objEquiv.injective
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ ?_))
      exact hg k
  exact (congrArg (Ω.app l) hz.symm).trans (congrArg (fun f ↦ f.app l z) h)

variable {S T : SSet.{0}} [SSet.KanComplex S] [SSet.KanComplex T] (q : S ⟶ T) {s : S _⦋0⦌}
  {t : T _⦋0⦌} (ht : q.app (op ⦋0⦌) s = t)

/-- A loop of loops of a connected space is null when its image is: so spheres with null image
are null. -/
theorem exists_filler_of_null_image (hS : ∀ x, SSet.π₀.mk x = SSet.π₀.mk s)
    (hinj : ∀ b : Δ[1] ⟶ loopsAt s, (∀ i, intervalVertex i ≫ b = SSet.const (constantLoop s)) →
      pathArrow (b ≫ loopsMap q ht) = HoArrow.id (constantLoop t) →
        pathArrow b = HoArrow.id (constantLoop s))
    (a : (∂Δ[3] : SSet.{0}) ⟶ S) (h : ∃ c, ∂Δ[3].ι ≫ c = a ≫ q) : ∃ b, ∂Δ[3].ι ≫ b = a := by
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (loopsAt s) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (loopsAt t) := kanComplex_hoPullback _ _
  obtain ⟨a', ha', hiff⟩ := exists_boundary_based s hS a
  suffices hb : ∃ b, ∂Δ[3].ι ≫ b = a' by
    obtain ⟨b, hb⟩ := hb
    obtain ⟨b', hb'⟩ := (hiff (𝟙 S)).2 ⟨b, by rw [hb, Category.comp_id]⟩
    exact ⟨b', hb'.trans (Category.comp_id _)⟩
  obtain ⟨Ω, hΩ⟩ := (hiff q).1 h
  let τ : Δ[2] ⟶ S := SSet.boundary.ι (2 : Fin 4) ≫ a'
  have hface : ∀ j : Fin 4, SSet.stdSimplex.δ j ≫ Ω = SSet.boundary.ι j ≫ a' ≫ q := fun j ↦ by
    rw [← SSet.boundary.ι_ι j, Category.assoc, hΩ]
  have hΩc : ∀ j : Fin 4, j ≠ 2 → SSet.stdSimplex.δ j ≫ Ω = SSet.const t := fun j hj ↦ by
    rw [hface, reassoc_of% ha' j hj, SSet.const_comp, ht]
  -- the sides of the face are constant
  have hτ : ∀ k : Fin 3, SSet.stdSimplex.δ k ≫ τ = SSet.const s := by
    have side : ∀ (k : Fin 3) (j : Fin 4) (i : Fin 3), j ≠ 2 →
        (SSet.stdSimplex.δ k ≫ SSet.stdSimplex.δ 2 : (Δ[1] : SSet.{0}) ⟶ Δ[3]) =
          SSet.stdSimplex.δ i ≫ SSet.stdSimplex.δ j →
        SSet.stdSimplex.δ k ≫ τ = SSet.const s := fun k j i hj h ↦ by
      have : SSet.stdSimplex.δ k ≫ SSet.boundary.ι (2 : Fin 4) =
          SSet.stdSimplex.δ i ≫ SSet.boundary.ι j := (cancel_mono ∂Δ[3].ι).1 (by
        rw [Category.assoc, SSet.boundary.ι_ι, h, Category.assoc, SSet.boundary.ι_ι])
      rw [reassoc_of% this, ha' j hj, SSet.comp_const]
    intro k
    fin_cases k
    · exact side 0 0 1 (by decide) (SSet.yonedaEquiv.injective (by
        ext i; fin_cases i <;> rfl))
    · exact side 1 1 1 (by decide) (SSet.yonedaEquiv.injective (by
        ext i; fin_cases i <;> rfl))
    · exact side 2 3 2 (by decide) (SSet.yonedaEquiv.injective (by
        ext i; fin_cases i <;> rfl))
  let u : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ S := SSet.squareMap ≫ τ
  let v : Fin 2 → ((Δ[1] : SSet.{0}) ⟶ Δ[1]) :=
    fun e ↦ SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)
  have hu : ∀ e : Fin 2, lift (v e) (𝟙 _) ≫ u = SSet.const s ∧
      lift (𝟙 _) (v e) ≫ u = SSet.const s := by
    refine Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [← hτ 1, ← Category.assoc]
      refine congrArg (· ≫ τ) (SSet.yonedaEquiv.injective ?_)
      ext i; fin_cases i <;> rfl
    · rw [← hτ 2, ← Category.assoc]
      refine congrArg (· ≫ τ) (SSet.yonedaEquiv.injective ?_)
      ext i; fin_cases i <;> rfl
    · rw [← hτ 0, ← Category.assoc]
      refine congrArg (· ≫ τ) (SSet.yonedaEquiv.injective ?_)
      ext i; fin_cases i <;> rfl
    · rw [← Category.assoc, SSet.lift_const_one_squareMap, SSet.const_comp]
      refine congrArg SSet.const ?_
      refine Eq.trans ?_ (const_app_vertex s (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
      rw [← hτ 0]
      refine congrArg (τ.app (op ⦋0⦌)) ?_
      ext i; fin_cases i; rfl
  let B : Δ[1] ⊗ Δ[1] ⟶ S := lift (snd _ _) (fst _ _) ≫ u
  have hB : ∀ e, pathSpace.incl (Δ[1] : SSet.{0}) e ≫ B = SSet.const s := fun e ↦ by
    rw [← Category.assoc, comp_lift, pathSpace.incl, lift_fst, lift_snd]
    exact (hu e).2
  let b := familyOfLoops s B hB
  have hb : ∀ e, intervalVertex e ≫ b = SSet.const (constantLoop s) := fun e ↦ by
    refine loops_hom_ext ?_
    rw [uncurry_familyOfLoops, uncurry_const_constantLoop, ← Category.assoc, comp_lift,
      whiskerLeft_fst, whiskerLeft_snd, intervalVertex, SSet.comp_const,
      show lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) (fst (Δ[1] : SSet.{0}) Δ[0]) =
        fst _ _ ≫ lift (v e) (𝟙 _) by simp [v, SSet.comp_const],
      Category.assoc, (hu e).1, SSet.comp_const]
  -- the image of the loop of loops is null along the tetrahedron
  have hΦ : pathArrow (b ≫ loopsMap q ht) = HoArrow.id (constantLoop t) := by
    let G : Δ[1] ⊗ ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⟶ T := prismMap ≫ Ω
    have hG : ∀ e, pathSpace.incl _ e ≫ G = SSet.const t := by
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> rw [← Category.assoc]
      · refine app_eq_of_face (hΩc 3 (by decide)) _ fun l x k ↦ ?_
        exact (show ∀ x v : Fin 2, prismVertex x 0 v ≠ 3 by decide)
          (SSet.stdSimplex.asOrderHom x.1 k) (SSet.stdSimplex.asOrderHom x.2 k)
      · refine app_eq_of_face (hΩc 0 (by decide)) _ fun l x k ↦ ?_
        exact (show ∀ x v : Fin 2, prismVertex x 1 v ≠ 0 by decide)
          (SSet.stdSimplex.asOrderHom x.1 k) (SSet.stdSimplex.asOrderHom x.2 k)
    have hbot : (Δ[1] : SSet.{0}) ◁ lift (𝟙 _) (v 0) ≫ prismMap =
        lift (snd _ _) (fst _ _) ≫ SSet.squareMap ≫ SSet.stdSimplex.δ (2 : Fin 4) := by
      apply SSet.hom_ext
      intro l
      ext x
      apply SSet.stdSimplex.objEquiv.injective
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ ?_))
      exact (show ∀ x r : Fin 2, prismVertex x r 0 =
        (2 : Fin 4).succAbove (SSet.squareVal x r) by decide)
        (SSet.stdSimplex.asOrderHom x.2 k) (SSet.stdSimplex.asOrderHom x.1 k)
    refine (pathArrow_eq_of_square (z := constantLoop t) (familyOfLoops t G hG)
      ?_ ?_ fun e ↦ ?_).trans (pathArrow_const _)
    · refine loops_hom_ext ?_
      rw [uncurry_familyOfLoops, show (b ≫ loopsMap q ht) ≫ hoPullback.path _ _ =
        curry B ≫ (ihom Δ[1]).map q by
          rw [Category.assoc, loopsMap, hoPullback.map_path, ← Category.assoc]
          exact congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _),
        uncurry_natural_right, uncurry_curry, ← Category.assoc, hbot, Category.assoc,
        Category.assoc, hface]
      simp only [B, u, τ, Category.assoc]
    · refine loops_hom_ext ?_
      rw [uncurry_familyOfLoops, uncurry_const_constantLoop, ← Category.assoc]
      refine app_eq_of_face (hΩc 0 (by decide)) _ fun l x k ↦ ?_
      exact (show ∀ x r : Fin 2, prismVertex x r 1 ≠ 0 by decide)
        (SSet.stdSimplex.asOrderHom x.2 k) (SSet.stdSimplex.asOrderHom x.1 k)
    · refine loops_hom_ext ?_
      rw [uncurry_familyOfLoops, uncurry_const_constantLoop, ← Category.assoc]
      fin_cases e
      · refine app_eq_of_face (hΩc 1 (by decide)) _ fun l x k ↦ ?_
        exact (show ∀ r v : Fin 2, prismVertex 0 r v ≠ 1 by decide)
          (SSet.stdSimplex.asOrderHom x.1 k) _
      · refine app_eq_of_face (hΩc 0 (by decide)) _ fun l x k ↦ ?_
        exact (show ∀ r v : Fin 2, prismVertex 1 r v ≠ 0 by decide)
          (SSet.stdSimplex.asOrderHom x.1 k) _
  obtain ⟨V, hV₂, hV₀, hV₁⟩ := exists_triangle_of_pathArrow_eq_id b hb (hinj b hb hΦ)
  let U : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ loopsAt s := SSet.squareMap ≫ V
  have hU₀ : lift (𝟙 _) (v 0) ≫ U = b := by
    rw [← hV₂, ← Category.assoc]
    refine congrArg (· ≫ V) (SSet.yonedaEquiv.injective ?_)
    ext i; fin_cases i <;> rfl
  have hU₁ : lift (𝟙 _) (v 1) ≫ U = SSet.const (constantLoop s) := by
    rw [← Category.assoc, SSet.lift_const_one_squareMap, SSet.const_comp]
    refine congrArg SSet.const ?_
    refine Eq.trans ?_ (const_app_vertex (constantLoop s)
      (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
    rw [← hV₀]
    refine congrArg (V.app (op ⦋0⦌)) ?_
    ext i; fin_cases i; rfl
  have hUx : ∀ e : Fin 2, lift (v e) (𝟙 _) ≫ U = SSet.const (constantLoop s) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [← hV₁, ← Category.assoc]
      refine congrArg (· ≫ V) (SSet.yonedaEquiv.injective ?_)
      ext i; fin_cases i <;> rfl
    · rw [← hV₀, ← Category.assoc]
      refine congrArg (· ≫ V) (SSet.yonedaEquiv.injective ?_)
      ext i; fin_cases i <;> rfl
  let W : Δ[1] ⊗ ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⟶ S := uncurry (U ≫ hoPullback.path _ _)
  have hWk : ∀ {A : SSet.{0}} (w : A ⟶ Δ[1]) (k : A ⟶ Δ[1] ⊗ Δ[1]),
      k ≫ U = SSet.const (constantLoop s) → lift w k ≫ W = SSet.const s := fun w k hk ↦ by
    rw [show lift w k = lift w (𝟙 _) ≫ _ ◁ k by simp, Category.assoc, ← uncurry_natural_left,
      ← Category.assoc k, hk, uncurry_const_constantLoop, SSet.comp_const]
  have hWx : ∀ (e : Fin 2) {A : SSet.{0}} (w y : A ⟶ Δ[1]),
      lift w (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) y) ≫ W = SSet.const s :=
    fun e A w y ↦ hWk _ _ (by
      rw [show lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) y = y ≫ lift (v e) (𝟙 _) by
        simp [v, SSet.comp_const], Category.assoc, hUx, SSet.comp_const])
  have hWw : ∀ (e : Fin 2) {A : SSet.{0}} (k : A ⟶ Δ[1] ⊗ Δ[1]),
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) k ≫ W = SSet.const s := fun e A k ↦ by
    rw [show lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) k =
      k ≫ pathSpace.incl _ e by simp [pathSpace.incl, SSet.comp_const], Category.assoc,
      ← pathSpace.comp_ev, Category.assoc]
    fin_cases e
    · refine (congrArg (k ≫ ·) (congrArg (U ≫ ·) (hoPullback.condition₀ _ _).symm)).trans ?_
      simp [SSet.comp_const]
    · refine (congrArg (k ≫ ·) (congrArg (U ≫ ·) (hoPullback.condition₁ _ _).symm)).trans ?_
      simp [SSet.comp_const]
  have hW₀ : ∀ {A : SSet.{0}} (w x : A ⟶ Δ[1]),
      lift w (lift x (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫ W = lift x w ≫ u := by
    intro A w x
    rw [show lift w (lift x (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) =
      lift w x ≫ _ ◁ lift (𝟙 _) (v 0) by simp [v, SSet.comp_const], Category.assoc,
      ← uncurry_natural_left, ← Category.assoc (lift (𝟙 _) (v 0)), hU₀,
      show b ≫ hoPullback.path _ _ = curry B from hoPullback.mk_path _ _ _ _ _, uncurry_curry]
    simp [B, comp_lift_assoc]
  -- the cylinder
  let P : Fin 4 → ((Δ[1] : SSet.{0}) ⊗ Δ[2] ⟶ S) := ![SSet.const s,
    lift (snd _ _ ≫ SSet.stdSimplex.σ 1) (lift (snd _ _ ≫ SSet.stdSimplex.σ 0) (fst _ _)) ≫ W,
    lift (snd _ _ ≫ SSet.stdSimplex.σ 0) (lift (snd _ _ ≫ SSet.stdSimplex.σ 1) (fst _ _)) ≫ W,
    SSet.const s]
  have hP : ∀ (j : Fin 4) (i : Fin 3), i ≠ 1 ∨ j = 0 ∨ j = 3 →
      (Δ[1] : SSet.{0}) ◁ SSet.stdSimplex.δ i ≫ P j = SSet.const s := by
    intro j i hi
    fin_cases j
    · exact SSet.comp_const _ _
    · change _ ◁ _ ≫ lift (snd _ _ ≫ SSet.stdSimplex.σ 1)
        (lift (snd _ _ ≫ SSet.stdSimplex.σ 0) (fst _ _)) ≫ W = _
      fin_cases i <;> simp at hi
      · simp only [Fin.reduceFinMk, comp_lift_assoc, comp_lift, whiskerLeft_snd_assoc,
          whiskerLeft_fst, δ_zero_σ_one, SSet.comp_const]
        exact hWw 1 _
      · simp only [Fin.reduceFinMk, comp_lift_assoc, comp_lift, whiskerLeft_snd_assoc,
          whiskerLeft_fst, δ_two_σ_zero, SSet.comp_const]
        exact hWx 0 _ _
    · change _ ◁ _ ≫ lift (snd _ _ ≫ SSet.stdSimplex.σ 0)
        (lift (snd _ _ ≫ SSet.stdSimplex.σ 1) (fst _ _)) ≫ W = _
      fin_cases i <;> simp at hi
      · simp only [Fin.reduceFinMk, comp_lift_assoc, comp_lift, whiskerLeft_snd_assoc,
          whiskerLeft_fst, δ_zero_σ_one, SSet.comp_const]
        exact hWx 1 _ _
      · simp only [Fin.reduceFinMk, comp_lift_assoc, comp_lift, whiskerLeft_snd_assoc,
          whiskerLeft_fst, δ_two_σ_zero, SSet.comp_const]
        exact hWw 0 _
    · exact SSet.comp_const _ _
  have hPc : ∀ (j j' : Fin 4) (i i' : Fin 3), (i ≠ 1 ∨ j = 0 ∨ j = 3) →
      (i' ≠ 1 ∨ j' = 0 ∨ j' = 3) →
      SSet.stdSimplex.δ i ≫ curry (P j) = SSet.stdSimplex.δ i' ≫ curry (P j') :=
    fun j j' i i' hi hi' ↦ by
      rw [← curry_natural_left, ← curry_natural_left, hP j i hi, hP j' i' hi']
  obtain ⟨Γ, hΓ⟩ := Canon.BoundaryColimit.exists_desc (n := 1) (fun j ↦ curry (P j)) (by
    intro j k hjk
    fin_cases j <;> fin_cases k <;> simp at hjk
    · refine hPc _ _ _ _ ?_ ?_ <;> simp [Fin.ext_iff]
    · refine hPc _ _ _ _ ?_ ?_ <;> simp [Fin.ext_iff]
    · refine hPc _ _ _ _ ?_ ?_ <;> simp [Fin.ext_iff]
    · change SSet.stdSimplex.δ (1 : Fin 3) ≫ curry (P 1) =
        SSet.stdSimplex.δ (1 : Fin 3) ≫ curry (P 2)
      rw [← curry_natural_left, ← curry_natural_left]
      simp only [P, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, comp_lift_assoc,
        comp_lift, whiskerLeft_snd_assoc, whiskerLeft_fst, δ_one_σ_one, δ_one_σ_zero]
    · refine hPc _ _ _ _ ?_ ?_ <;> simp [Fin.ext_iff]
    · refine hPc _ _ _ _ ?_ ?_ <;> simp [Fin.ext_iff])
  let C := (β_ (∂Δ[3] : SSet.{0}) Δ[1]).hom ≫ uncurry Γ
  have hC : ∀ e : Fin 2, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) ≫ C =
      Γ ≫ pathSpace.ev S e := fun e ↦ by
    rw [pathSpace.comp_ev, ← Category.assoc]
    congr 1
  have hend : ∀ (e : Fin 2) (j : Fin 4),
      SSet.boundary.ι j ≫ Γ ≫ pathSpace.ev S e = pathSpace.incl _ e ≫ P j := fun e j ↦ by
    rw [← Category.assoc, hΓ, pathSpace.comp_ev, uncurry_curry]
  obtain ⟨c, hc⟩ := exists_comp_eq_of_cylinder ∂Δ[3].ι C 1 0 (SSet.const s) (by
    rw [hC, SSet.comp_const]
    refine SSet.boundary.hom_ext fun j ↦ ?_
    rw [hend, SSet.comp_const]
    fin_cases j
    · exact SSet.comp_const _ _
    · simp only [P, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val_zero,
        comp_lift_assoc, comp_lift, pathSpace.incl, lift_fst, lift_snd_assoc, Category.id_comp]
      refine hWk _ _ ?_
      rw [show lift (SSet.stdSimplex.σ 0) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) =
        SSet.stdSimplex.σ 0 ≫ lift (𝟙 _) (v 1) by simp [v, SSet.comp_const], Category.assoc,
        hU₁, SSet.comp_const]
    · simp only [P, Fin.reduceFinMk, Matrix.cons_val, comp_lift_assoc, comp_lift, pathSpace.incl,
        lift_fst, lift_snd_assoc, Category.id_comp]
      refine hWk _ _ ?_
      rw [show lift (SSet.stdSimplex.σ 1) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) =
        SSet.stdSimplex.σ 1 ≫ lift (𝟙 _) (v 1) by simp [v, SSet.comp_const], Category.assoc,
        hU₁, SSet.comp_const]
    · exact SSet.comp_const _ _)
  refine ⟨c, hc.trans ((hC 0).trans (SSet.boundary.hom_ext fun j ↦ ?_))⟩
  rw [hend]
  fin_cases j
  · exact (SSet.comp_const _ _).trans (ha' 0 (by decide)).symm
  · simp only [P, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val_zero,
      comp_lift_assoc, comp_lift, pathSpace.incl, lift_fst, lift_snd_assoc, Category.id_comp]
    rw [hW₀, ha' 1 (by decide),
      show lift (SSet.stdSimplex.σ 0) (SSet.stdSimplex.σ 1) ≫ u =
        SSet.stdSimplex.σ 1 ≫ SSet.stdSimplex.δ (1 : Fin 3) ≫ τ from
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ τ) (SSet.yonedaEquiv.injective
            (by ext i; fin_cases i <;> rfl))) |>.trans (Category.assoc _ _ _),
      hτ, SSet.comp_const]
  · simp only [P, Fin.reduceFinMk, Matrix.cons_val, comp_lift_assoc, comp_lift, pathSpace.incl,
      lift_fst, lift_snd_assoc, Category.id_comp]
    rw [hW₀, show lift (SSet.stdSimplex.σ 1) (SSet.stdSimplex.σ 0) ≫ u = τ from
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ τ) (SSet.yonedaEquiv.injective
        (by ext i; fin_cases i <;> rfl)))).trans (Category.id_comp τ)]
  · exact (SSet.comp_const _ _).trans (ha' 3 (by decide)).symm

/-- **The homotopy fibres fill.** -/
theorem exists_filler_hoFiber (hS : ∀ x, SSet.π₀.mk x = SSet.π₀.mk s)
    (hS₄ : ∀ m, 4 ≤ m → ∀ a : (∂Δ[m] : SSet.{0}) ⟶ S, ∃ g, ∂Δ[m].ι ≫ g = a)
    (hT₄ : ∀ m, 4 ≤ m → ∀ a : (∂Δ[m] : SSet.{0}) ⟶ T, ∃ g, ∂Δ[m].ι ≫ g = a)
    (hinj : ∀ b : Δ[1] ⟶ loopsAt s, (∀ i, intervalVertex i ≫ b = SSet.const (constantLoop s)) →
      pathArrow (b ≫ loopsMap q ht) = HoArrow.id (constantLoop t) →
        pathArrow b = HoArrow.id (constantLoop s))
    (m : ℕ) (hm : 3 ≤ m) (a : (∂Δ[m] : SSet.{0}) ⟶ hoFiber q t) :
    ∃ g : Δ[m] ⟶ hoFiber q t, ∂Δ[m].ι ≫ g = a := by
  change (∂Δ[m] : SSet.{0}) ⟶ hoPullback q (SSet.const t : Δ[0] ⟶ T) at a
  change ∃ g : Δ[m] ⟶ hoPullback q (SSet.const t : Δ[0] ⟶ T), ∂Δ[m].ι ≫ g = a
  -- the image extends
  let Q := a ≫ hoPullback.path q (SSet.const t : Δ[0] ⟶ T)
  have hQ₀ : pathSpace.incl _ 0 ≫ uncurry Q =
      (a ≫ hoPullback.fst q (SSet.const t : Δ[0] ⟶ T)) ≫ q := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₀, Category.assoc]
  have hQ₁ : pathSpace.incl _ 1 ≫ uncurry Q = SSet.const t := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁, ← Category.assoc,
      SSet.comp_const]
  obtain ⟨b, hb⟩ : ∃ b, ∂Δ[m].ι ≫ b = a ≫ hoPullback.fst q (SSet.const t : Δ[0] ⟶ T) := by
    obtain hm' | rfl : 4 ≤ m ∨ m = 3 := by omega
    · exact hS₄ m hm' _
    · refine exists_filler_of_null_image q ht hS hinj _ ?_
      have e : ∀ i : Fin 2, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
          (β_ (∂Δ[3] : SSet.{0}) Δ[1]).hom ≫ uncurry Q =
            pathSpace.incl _ i ≫ uncurry Q := fun i ↦ by
        rw [← Category.assoc]
        congr 1
      obtain ⟨c, hc⟩ := exists_comp_eq_of_cylinder (∂Δ[3].ι)
        ((β_ (∂Δ[3] : SSet.{0}) Δ[1]).hom ≫ uncurry Q) 1 0 (SSet.const t)
        (by rw [e, hQ₁, SSet.comp_const])
      exact ⟨c, hc.trans ((e 0).trans hQ₀)⟩
  -- and the paths lift
  let A : SSet.{0} := (∂Δ[m] : SSet.{0})
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{0})
    (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι (∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).ι
  have hlift : HasLiftingProperty sq.ι (terminal.from T) := by
    have := isFibrant_iff_of_isTerminal (terminal.from T) terminalIsTerminal |>.1 inferInstance
    exact (internalHomAdjunction₂.hasLiftingProperty_iff sq (restrictSquare _ _)).2
      ((hasLiftingProperty_restrictFib_swap _ _ _).1
        ((hasLiftingProperty_unionProd_iff _ _ _).1
          (hasLiftingProperty_prism _ (liftsFrom_terminal hT₄ (m + 1) (by omega)))))
  have w : (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι ▷ A ≫ uncurry Q =
      (∂Δ[1] : SSet.{0}) ◁ ∂Δ[m].ι ≫ boundaryOneTensorDesc (b ≫ q) (SSet.const t) := by
    rw [boundary_ι_whiskerRight_comp, whiskerLeft_boundaryOneTensorDesc, hQ₀, hQ₁,
      reassoc_of% hb, Category.assoc, SSet.comp_const]
  let d : sq.pt ⟶ T := sq.isPushout.desc (uncurry Q)
    (boundaryOneTensorDesc (b ≫ q) (SSet.const t)) w
  have hd : CommSq d sq.ι (terminal.from T) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨e₀, e₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq (L := hd.lift) (by
    have h := congrArg (sq.inr ≫ ·) hd.fac_left
    simp only [Functor.PushoutObjObj.inr_ι_assoc] at h
    exact h.trans (sq.isPushout.inr_desc _ _ _))
  have hL : (Δ[1] : SSet.{0}) ◁ ∂Δ[m].ι ≫ hd.lift = uncurry Q := by
    have h := congrArg (sq.inl ≫ ·) hd.fac_left
    simp only [Functor.PushoutObjObj.inl_ι_assoc] at h
    exact h.trans (sq.isPushout.inl_desc _ _ _)
  refine ⟨hoPullback.mk b (SSet.stdSimplex.isTerminalObj₀.from _) (curry hd.lift)
    (by rw [pathSpace.comp_ev, uncurry_curry, e₀])
    (by rw [pathSpace.comp_ev, uncurry_curry, e₁, SSet.comp_const]),
    hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_⟩
  · rw [Category.assoc, hoPullback.mk_fst, hb]
  · rw [Category.assoc, hoPullback.mk_path]
    exact uncurry_injective ((uncurry_natural_left _ _).trans (uncurry_curry hd.lift ▸ hL))

end FusionFieldTheory
