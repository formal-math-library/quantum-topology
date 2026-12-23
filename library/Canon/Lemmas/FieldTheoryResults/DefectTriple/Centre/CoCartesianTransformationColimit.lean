/-
Colimits of diagrams joined by a transformation with coCartesian components.
-/
import Canon.Lemmas.InfinityCat.CoCartesianColimit
import Canon.Lemmas.InfinityCat.ColimitTransformation
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.SmallModelCells
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Colimits along transformations with coCartesian components

Let `q : V ⟶ S` be an inner fibration of quasicategories and let a cocone under a transformation
`τ : D ⇒ F` with `q`-coCartesian components be given.  If it is a colimit cocone on `F` and its
image on `D ≫ q` is one, it is a colimit cocone on `D`.  Indeed, objects under `D` whose images
are moved into objects under `τ ≫ q` lift to objects under `τ`, and these are the objects under
`F`.

## Main results

* `FieldTheoryResults.DefectTriple.exists_extension_firstVertex`: families over a simplex extend from its
  first vertex and a subcomplex with all the vertices.
* `FieldTheoryResults.DefectTriple.isColimitCocone_of_coCartesian_components`: the reflection of colimits.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {K V S : SSet.{u}}

/-- The constant simplex of `Δ[m]` at the first vertex. -/
private abbrev firstSimplex (m : ℕ) (d : SimplexCategoryᵒᵖ) : (Δ[m] : SSet.{u}).obj d :=
  (Δ[m] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0)

/-- The simplices of `X ⊗ Δ[m]` over the first vertex. -/
private def overFirst (X : SSet.{u}) (m : ℕ) : (X ⊗ Δ[m] : SSet.{u}).Subcomplex where
  obj _ := {x | ∀ l, stdSimplex.asOrderHom x.2 l = 0}
  map φ _ hx l := hx (φ.unop.toOrderHom l)

/-- A simplex of `Δ[1]` outside the boundary starts at the vertex `0`. -/
private theorem apply_zero_of_notMem_boundary {m : ℕ} {t : (Δ[1] : SSet.{u}) _⦋m⦌}
    (ht : t ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋m⦌)) :
    stdSimplex.asOrderHom t 0 = 0 := by
  obtain ⟨i, hi⟩ := not_not.1 ht 0
  exact le_antisymm (hi ▸ (stdSimplex.asOrderHom t).monotone (Fin.zero_le i)) (Fin.zero_le _)

/-- A family over a simplex, given over its first vertex and on a simplicial subset `A` of the
parameters with all the vertices, extends when it is constant at the first vertices of the
parameters outside `A`. -/
theorem exists_extension_firstVertex [Quasicategory S] {B : SSet.{u}} (A : B.Subcomplex)
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) {m : ℕ} (φ : B ⟶ S)
    (g : (A : SSet.{u}) ⊗ Δ[m] ⟶ S)
    (hg : ∀ d x (hx : x ∈ A.obj d), g.app d (⟨x, hx⟩, firstSimplex m d) = φ.app d x)
    (hedge : ∀ (j : ℕ) (b : B _⦋j + 1⦌), b ∉ A.obj (op ⦋j + 1⦌) →
      CartesianMonoidalCategory.lift
        (SSet.const (Y := (A : SSet.{u}))
          ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋j + 1⦌ 0).op b, hA _⟩) (𝟙 Δ[m]) ≫ g =
        SSet.const (φ.app _ (B.map (SimplexCategory.const ⦋0⦌ ⦋j + 1⦌ 0).op b))) :
    ∃ W : B ⊗ Δ[m] ⟶ S, (∀ d x (hx : x ∈ A.obj d) y, W.app d (x, y) = g.app d (⟨x, hx⟩, y)) ∧
      ∀ d b, W.app d (b, firstSimplex m d) = φ.app d b := by
  let C : SSet.{u} := B ⊗ Δ[m]
  let rim : C.Subcomplex := A.preimage (fst _ _)
  obtain ⟨f, hf₀, hf₁⟩ := InfinityCat.exists_glue (overFirst B m) rim (overFirst B m ⊔ rim) le_rfl
    ((overFirst B m).ι ≫ fst _ _ ≫ φ)
    (CartesianMonoidalCategory.lift (Subcomplex.lift (rim.ι ≫ fst _ _)
      (by rintro d _ ⟨x, rfl⟩; exact x.2)) (rim.ι ≫ snd _ _) ≫ g)
    (fun d x h₀ h₁ => (hg d x.1 h₁).symm.trans
      (congrArg (fun t => g.app d (⟨x.1, h₁⟩, t))
        (SSet.stdSimplex.ext _ _ fun l => (h₀ l).symm)))
  let A' : C.Subcomplex := overFirst B m ⊔ rim
  let c : Δ[1] ⊗ (A' : SSet.{u}) ⟶ (A' : SSet.{u}) := Subcomplex.lift
    (Δ[1] ◁ A'.ι ≫ CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _)
      (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ fromFirstVertex m)) (by
      rintro d _ ⟨⟨t, x, hx⟩, rfl⟩
      rcases hx with h | h
      · refine Or.inl fun l => ?_
        change (if stdSimplex.asOrderHom t l = 0 then 0 else stdSimplex.asOrderHom x.2 l) = 0
        rw [show stdSimplex.asOrderHom x.2 l = 0 from h l, ite_self]
      · exact Or.inr h)
  have hA' : ∀ b : C _⦋0⦌, b ∈ A'.obj (op ⦋0⦌) := fun b => Or.inr (hA b.1)
  obtain ⟨l, hl, -⟩ := HomInitial.exists_extension_zero A' hA' (c ≫ f) (fst _ _ ≫ φ)
    (by
      ext d ⟨x, hx⟩
      refine hf₀ d _ (c.app d (endSimplex d 0, ⟨x, hx⟩)).2 fun j => ?_
      exact (if_pos rfl : (if (0 : Fin 2) = 0 then (0 : Fin (m + 1))
        else stdSimplex.asOrderHom x.2 j) = 0))
    (fun j b _ hb => by
      refine ⟨φ.app _ (B.map (SimplexCategory.const ⦋0⦌ ⦋j + 1⦌ 0).op b.1), ?_⟩
      refine (hf₁ _ _ _ (by exact A.map _ (hA _))).trans ?_
      refine (congrArg (fun ψ => ψ.app _ ((fromFirstVertex m).app _
        (stdSimplex.objEquiv.symm (𝟙 _), (Δ[m] : SSet.{u}).map
          (SimplexCategory.const ⦋1⦌ ⦋j + 1⦌ 0).op b.2)))
          (hedge j b.1 fun h => hb (Or.inr h))).trans ?_
      exact (SSet.const_app_edge _ _))
  have key : ∀ d x (hx : x ∈ A'.obj d), l.app d (endSimplex d 1, x) = f.app d ⟨x, hx⟩ :=
    fun d x hx => by
      refine (congrArg (fun ψ => ψ.app d (endSimplex d 1, ⟨x, hx⟩)) hl).trans ?_
      have e : c.app d (endSimplex d 1, ⟨x, hx⟩) = ⟨x, hx⟩ :=
        Subtype.ext (Prod.ext rfl (fromFirstVertex_one m d x.2))
      exact congrArg (f.app d) e
  refine ⟨ι₁ ≫ (β_ _ _).hom ≫ l, fun d x hx y => ?_, fun d b => ?_⟩
  · exact (key d (x, y) (Or.inr hx)).trans (hf₁ d _ _ hx)
  · exact (key d (b, firstSimplex m d) (Or.inl fun _ => rfl)).trans
      (hf₀ d _ _ fun _ => rfl)

variable [Quasicategory V] [Quasicategory S]

/-- **Colimits are reflected along transformations with coCartesian components.**  A cocone
under a transformation whose components are coCartesian is a colimit cocone on the source as
soon as it is one on the target and its image on the source is one. -/
theorem isColimitCocone_of_coCartesian_components (q : V ⟶ S) [InnerFibration q]
    {G : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ V} {z : V _⦋0⦌} (hG : ι₁ ≫ G = SSet.const z)
    (hτ : ∀ k : K _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ ι₀ ≫ G)))
    (hF : IsColimitCocone ((ι₁ ▷ Δ[1]) ≫ G) z)
    (hD : IsColimitCocone ((ι₀ ▷ Δ[1]) ≫ G ≫ q) (q.app _ z)) :
    IsColimitCocone ((ι₀ ▷ Δ[1]) ≫ G) z := by
  let τ : K ⊗ Δ[1] ⟶ V := ι₀ ≫ G
  have hx : ∀ i : K ⟶ K ⊗ Δ[1], ι₁ ≫ (i ▷ Δ[1]) ≫ G = SSet.const z := fun i => by
    rw [ι₁_comp_assoc, hG, comp_const]
  have hp : ∀ i : K ⟶ K ⊗ Δ[1], ι₀ ≫ (i ▷ Δ[1]) ≫ G = i ≫ τ := fun i => ι₀_comp_assoc _ _
  refine (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ z (hp ι₀) (hx ι₀)).2
    fun n σ hσ => ?_
  obtain ⟨GD, v, hGD₀, hGD₁, rfl⟩ := altSlice.exists_lift_eq σ
  let i0 : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n 0
  have hG00 : ((K ◁ SSet.yonedaEquiv.symm i0) ▷ Δ[1]) ≫ GD =
      (fst K Δ[0] ▷ Δ[1]) ≫ (ι₀ ▷ Δ[1]) ≫ G :=
    congrArg (fun t : (altSlice (ι₀ ≫ τ)) _⦋0⦌ => t.1.1) hσ
  have hv : SSet.yonedaEquiv.symm i0 ≫ v = SSet.const z :=
    congrArg (fun t : (altSlice (ι₀ ≫ τ)) _⦋0⦌ => t.1.2) hσ
  have hfirst : ∀ d (y : (∂Δ[n + 1] : SSet.{u}).obj d),
      (∀ l, stdSimplex.asOrderHom y.1 l = 0) → y = (SSet.yonedaEquiv.symm i0).app d
        (firstSimplex 0 d) :=
    fun d y h => Subtype.ext (SSet.stdSimplex.ext _ _ fun l => h l)
  have hvfirst : ∀ d (y : (∂Δ[n + 1] : SSet.{u}).obj d),
      (∀ l, stdSimplex.asOrderHom y.1 l = 0) → v.app d y = (SSet.const z : Δ[0] ⟶ V).app d
        (firstSimplex 0 d) := fun d y h => by
    rw [hfirst d y h]
    exact congrArg (fun ψ : (Δ[0] : SSet.{u}) ⟶ V => ψ.app d (firstSimplex 0 d)) hv
  have hx' : ι₁ ≫ (ι₀ ▷ Δ[1]) ≫ G ≫ q = (SSet.const (q.app _ z) : K ⟶ S) := by
    rw [reassoc_of% (hx ι₀), const_comp]
  obtain ⟨w, hw⟩ := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf (p := (ι₀ ≫ τ) ≫ q)
    _ (q.app _ z) (by simp [τ]) hx').1 hD n
    (altSlice.lift (GD ≫ q) (v ≫ q) (by rw [← Category.assoc, hGD₀, Category.assoc])
      (by rw [← Category.assoc, hGD₁, Category.assoc])) (by
      refine altSlice.obj_ext ?_ ?_
      · change ((K ◁ SSet.yonedaEquiv.symm i0) ▷ Δ[1]) ≫ GD ≫ q =
          (fst K Δ[0] ▷ Δ[1]) ≫ (ι₀ ▷ Δ[1]) ≫ G ≫ q
        rw [reassoc_of% hG00]
      · change SSet.yonedaEquiv.symm i0 ≫ v ≫ q = SSet.const (q.app _ z)
        rw [← Category.assoc, hv, const_comp])
  obtain ⟨U, wS, hU₀, hU₁, rfl⟩ := altSlice.exists_lift_eq w
  rw [altSlice.comp_lift] at hw
  obtain ⟨hUG, hwv⟩ := altSlice.eq_of_lift_eq hw
  have hUapp : ∀ d (k : K.obj d) (y : (∂Δ[n + 1] : SSet.{u}).obj d) t,
      U.app d ((k, y.1), t) = q.app d (GD.app d ((k, y), t)) := fun d k y t =>
    congrArg (fun ψ => ψ.app d ((k, y), t)) hUG
  have hUfirst : ∀ d (k : K.obj d) (t : (Δ[1] : SSet.{u}).obj d),
      U.app d ((k, firstSimplex (n + 1) d), t) = (G ≫ q).app d ((k, endSimplex d 0), t) :=
    fun d k t => (hUapp d k ((SSet.yonedaEquiv.symm i0).app d (firstSimplex 0 d)) t).trans
      (congrArg (fun ψ => q.app d (ψ.app d ((k, firstSimplex 0 d), t))) hG00)
  -- extension of the image to objects under the image of the transformation
  let M : SSet.{u} := (K ⊗ Δ[1]) ⊗ Δ[n + 1]
  let L : M.Subcomplex := (overFirst K 1).preimage (fst _ _)
  obtain ⟨f, hf₀, hf₁, hfL⟩ := exists_glueEnds L
    ((L.ι ▷ Δ[1]) ≫ ((fst K Δ[1] ▷ Δ[n + 1]) ▷ Δ[1]) ≫ U)
    (fst _ _ ≫ τ ≫ q) (snd _ _ ≫ wS)
    (by
      ext d ⟨⟨⟨k, s⟩, y⟩, hy⟩
      refine (congrArg (fun ψ => ψ.app d (k, y)) hU₀).trans
        (congrArg (fun s' => (τ ≫ q).app d (k, s')) ?_)
      exact SSet.stdSimplex.ext _ _ fun l => (hy l).symm)
    (by
      ext d ⟨⟨⟨k, s⟩, y⟩, hy⟩
      exact congrArg (fun ψ => ψ.app d (k, y)) hU₁)
  let A : ((K ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    (overFirst K 1).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let perm : (A : SSet.{u}) ⊗ Δ[n + 1] ⟶
      (L.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) :=
    Subcomplex.lift (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift
      (fst _ _ ≫ A.ι ≫ fst _ _) (snd _ _)) (fst _ _ ≫ A.ι ≫ snd _ _)) (by
      rintro d _ ⟨⟨⟨x, hx⟩, y⟩, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2
        ((Subcomplex.mem_unionProd_iff _ _ _).1 hx))
  obtain ⟨W, hWA, hWfirst⟩ := exists_extension_firstVertex A
    (fun b => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ])))
    (m := n + 1) (G ≫ q) (perm ≫ f)
    (fun d x hxA => by
      obtain ⟨⟨k, s⟩, t⟩ := x
      obtain ht | hs := (Subcomplex.mem_unionProd_iff _ _ _).1 hxA
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
        fin_cases i
        · exact hf₀ d _ rfl
        · refine (hf₁ d _ rfl).trans (Eq.trans ?_
            (congrArg (fun ψ => q.app d (ψ.app d (k, s))) hG).symm)
          refine (congrArg (fun ψ => ψ.app d
            ((SSet.yonedaEquiv.symm i0).app d (firstSimplex 0 d))) hwv).trans ?_
          exact congrArg (fun ψ => q.app d (ψ.app d (firstSimplex 0 d))) hv
      · refine (hfL d _ (by exact hs)).trans ((hUfirst d k t).trans ?_)
        exact congrArg (fun s' => (G ≫ q).app d ((k, s'), t))
          (SSet.stdSimplex.ext _ _ fun l => (hs l).symm))
    (fun j b hb => by
      have ht := apply_zero_of_notMem_boundary
        fun h => hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      ext d y
      refine (hf₀ d _ (SSet.stdSimplex.ext _ _ fun _ => ht)).trans ?_
      refine (NatTrans.naturality_apply (τ ≫ q) _ _).trans ?_
      refine congrArg (S.map _) ?_
      exact congrArg (fun t' => (G ≫ q).app _
        (((K ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋j + 1⦌ 0).op b.1), t'))
        (SSet.stdSimplex.ext _ _ fun _ => ht.symm))
  -- lift of the objects under the source to objects under the transformation
  let N : SSet.{u} := Δ[1] ⊗ (K ⊗ (∂Δ[n + 1] : SSet.{u}))
  let F₀ : (K ⊗ (∂Δ[n + 1] : SSet.{u})).Subcomplex :=
    (overFirst K (n + 1)).preimage (K ◁ ∂Δ[n + 1].ι)
  obtain ⟨g, hg₀, hg₁, hgF⟩ := exists_glueEnds (F₀.preimage (snd Δ[1] _) : N.Subcomplex)
    (((Subcomplex.ι _ ≫ CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _) (fst _ _)) ▷ Δ[1]) ≫ G)
    (CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ τ) (snd _ _ ≫ snd _ _ ≫ v)
    (by rw [ι₀_comp_assoc]; rfl)
    (by
      rw [ι₁_comp_assoc, hG]
      ext d ⟨⟨s, k, y⟩, hy⟩
      exact (hvfirst d y hy).symm)
  let A₃ : ((K ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    F₀.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let perm₃ : Δ[1] ⊗ (A₃ : SSet.{u}) ⟶ ((F₀.preimage (snd Δ[1] _) : N.Subcomplex).unionProd
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) :=
    Subcomplex.lift (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift
      (fst _ _) (snd _ _ ≫ A₃.ι ≫ fst _ _)) (snd _ _ ≫ A₃.ι ≫ snd _ _)) (by
      rintro d _ ⟨⟨s, x, hx⟩, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2
        ((Subcomplex.mem_unionProd_iff _ _ _).1 hx))
  let vq : Δ[1] ⊗ ((K ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1]) ⟶ S :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _))
      (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _ ≫ snd _ _ ≫ ∂Δ[n + 1].ι) ≫ W
  have hWzero : ∀ d (k : K.obj d) (y : (∂Δ[n + 1] : SSet.{u}).obj d) t,
      W.app d (((k, endSimplex d 0), t), y.1) = q.app d (GD.app d ((k, y), t)) := fun d k y t =>
    ((hWA d ((k, endSimplex d 0), t)
      ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr fun _ => rfl)) y.1).trans
        (hfL d _ fun _ => rfl)).trans (hUapp d k y t)
  have hend : ∀ d k s (i : Fin 2), ((k, s), endSimplex d i) ∈ A.obj d := fun d k s i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (endSimplex_mem_boundary d i))
  have hA₃ : ∀ b : ((K ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] : SSet.{u}) _⦋0⦌,
      b ∈ A₃.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  obtain ⟨l, hlA, hl₀, -⟩ := exists_lift_homotopy_zero (p := q) A₃ hA₃ (perm₃ ≫ g) GD vq
    (by
      ext d ⟨⟨⟨k, y⟩, t⟩, hxA⟩
      obtain ht | hy := (Subcomplex.mem_unionProd_iff _ _ _).1 hxA
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
        fin_cases i
        · exact (hg₀ d _ rfl).trans (congrArg (fun ψ => ψ.app d (k, y)) hGD₀).symm
        · exact (hg₁ d _ rfl).trans (congrArg (fun ψ => ψ.app d (k, y)) hGD₁).symm
      · refine (hgF d _ (by exact hy)).trans ?_
        refine Eq.trans ?_ (congrArg (fun y' => GD.app d ((k, y'), t)) (hfirst d y hy)).symm
        exact (congrArg (fun ψ => ψ.app d ((k, firstSimplex 0 d), t)) hG00).symm)
    (by
      ext d ⟨s, ⟨⟨k, y⟩, t⟩, hxA⟩
      obtain ht | hy := (Subcomplex.mem_unionProd_iff _ _ _).1 hxA
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
        fin_cases i
        · refine (congrArg (q.app d) (hg₀ d _ rfl)).trans ?_
          refine Eq.trans ?_ (hWA d _ (hend d k s 0) y.1).symm
          exact (hf₀ d (perm.app d (⟨_, hend d k s 0⟩, y.1)) rfl).symm
        · refine (congrArg (q.app d) (hg₁ d _ rfl)).trans ?_
          refine Eq.trans ?_ (hWA d _ (hend d k s 1) y.1).symm
          refine Eq.trans ?_ (hf₁ d (perm.app d (⟨_, hend d k s 1⟩, y.1)) rfl).symm
          exact (congrArg (fun ψ => ψ.app d y) hwv).symm
      · refine (congrArg (q.app d) (hgF d _ (by exact hy))).trans ?_
        refine (hWfirst d ((k, s), t)).symm.trans ?_
        exact congrArg (fun y' => W.app d (((k, s), t), y'))
          (SSet.stdSimplex.ext _ _ fun l => (hy l).symm))
    (by
      ext d ⟨⟨k, y⟩, t⟩
      exact (hWzero d k y t).symm)
    (fun j b _ hb => by
      have ht := apply_zero_of_notMem_boundary
        fun h => hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      refine Eq.mp (congrArg (IsCoCartesianEdge q) ?_)
        (hτ (K.map (SimplexCategory.const ⦋0⦌ ⦋j + 1⦌ 0).op b.1.1))
      symm
      refine congrArg SSet.yonedaEquiv ?_
      ext d s
      exact hg₀ d _ (SSet.stdSimplex.ext _ _ fun _ => ht))
  let Gτ : ((K ⊗ Δ[1]) ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶ V :=
    CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _ ≫ snd _ _)
      (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift
        (fst _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _)) (snd _ _)) ≫ l
  have hl : ∀ d k s y t (hxA : ((k, y), t) ∈ A₃.obj d),
      Gτ.app d (((k, s), y), t) = (perm₃ ≫ g).app d (s, ⟨((k, y), t), hxA⟩) :=
    fun d k s y t hxA => congrArg (fun ψ => ψ.app d (s, ⟨((k, y), t), hxA⟩)) hlA
  have hend₃ : ∀ d k y (i : Fin 2), ((k, y), endSimplex d i) ∈ A₃.obj d := fun d k y i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (endSimplex_mem_boundary d i))
  have hGτ₀ : ι₀ ≫ Gτ = fst _ _ ≫ τ := by
    ext d ⟨⟨k, s⟩, y⟩
    exact (hl d k s y _ (hend₃ d k y 0)).trans (hg₀ d _ rfl)
  have hGτ₁ : ι₁ ≫ Gτ = snd _ _ ≫ v := by
    ext d ⟨⟨k, s⟩, y⟩
    exact (hl d k s y _ (hend₃ d k y 1)).trans (hg₁ d _ rfl)
  -- objects under the transformation are objects under its target
  have hinit : IsStronglyInitial (altSlice.coconeVertexOf (p := τ) G z rfl hG) := by
    rw [← isStronglyInitial_app_iff_of_trivialFibration
      (altSlice.trivialFibrations_precompOf_one τ)]
    refine Eq.mp (congrArg IsStronglyInitial ?_)
      ((isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ z (hp ι₁) (hx ι₁)).1 hF)
    refine altSlice.obj_ext ?_ rfl
    change (fst K Δ[0] ▷ Δ[1]) ≫ (ι₁ ▷ Δ[1]) ≫ G =
      ((ι₁ : K ⟶ K ⊗ Δ[1]) ▷ Δ[0]) ▷ Δ[1] ≫ (fst (K ⊗ Δ[1]) Δ[0] ▷ Δ[1]) ≫ G
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whiskerRight_fst]
  obtain ⟨T, hT⟩ := hinit n (altSlice.lift Gτ v hGτ₀ hGτ₁) (by
    refine altSlice.obj_ext ?_ hv
    ext d ⟨⟨⟨k, s⟩, o⟩, t⟩
    have hy : ∀ l, stdSimplex.asOrderHom ((SSet.yonedaEquiv.symm i0).app d o).1 l = 0 :=
      fun _ => rfl
    exact (hl d k s _ t (by exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hy))).trans
      (hgF d _ (by exact hy)))
  refine ⟨T ≫ altSlice.precompOf ι₀ rfl, ?_⟩
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hT)).trans ?_
  rw [altSlice.lift_precompOf]
  congr 1

end FieldTheoryResults.DefectTriple
