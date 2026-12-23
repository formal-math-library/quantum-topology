/-
Cylinders of families of open disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.Total
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.FamilyDiscs
import Canon.Bridge.Proofs.InfinityCat.CylinderEnds
import Canon.Bridge.Proofs.InfinityCat.Rectification.ExtensionAlong
import Canon.Bridge.Proofs.InfinityCat.TopCylinders

/-!
# Cylinders of families of open disks

A natural transformation between two diagrams of families, continued by families, gives a
cylinder of chains over the last family.  A section with colimit cocones on the disks over every
family which inverts the components of the transformation at the disks has a colimit cocone
along the chains of the first diagram continued by the last family as soon as the second diagram
is cofinal in the disks over it.

## Main definitions and results

* `FactorizationHomology.Mfld2Op.cylinderNerve`
* `FactorizationHomology.Mfld2Op.isColimitCylinder_of_val`
* `FactorizationHomology.Mfld2Op.isColimitCylinder_of_cylinder`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat InfinityCat.OperadicNerve
open InfinityCat.Rectification
open CartesianMonoidalCategory (fst snd lift)
open Canon (SegalGamma)
open Canon.RelativeExtension (PartialSection sliceCocone sliceCylinder vertexValue vertexObj
  baseChain slice)

noncomputable section

namespace SSet.overVertex

variable {T : Type u} [Preorder T] {X : SSet.{u}} (M : nerve (Fin 2 × WithTop T) ⟶ X)
  {x : X _⦋0⦌} (hx : M.app (op ⦋0⦌) (ComposableArrows.mk₀ (1, ⊤)) = x) {P : X _⦋0⦌ → Prop}

/-- The cylinder on chains lies in the slice on the vertices with a property when the images of
its vertices have it. -/
theorem ofTopCylinder_app_mem
    (hP : ∀ (v : Fin 2) (t : T), P (M.app (op ⦋0⦌) (ComposableArrows.mk₀ (v, (t : WithTop T)))))
    {m : SimplexCategoryᵒᵖ} (z : (nerve T ⊗ Δ[1]).obj m) :
    (ofTopCylinder M hx).app m z ∈ (slice P x).obj m := fun i ↦ by
  let w := (nerve T ⊗ Δ[1]).map (SimplexCategory.const ⦋0⦌ m.unop i).op z
  have h₁ : P ((forget x).app (op ⦋0⦌) ((ofTopCylinder M hx).app (op ⦋0⦌) w)) := by
    rw [ofTopCylinder_forget_vertex]
    exact hP _ _
  have h₂ := NatTrans.naturality_apply (ofTopCylinder M hx)
    (SimplexCategory.const ⦋0⦌ m.unop i).op z
  exact h₂ ▸ h₁

variable (hP : ∀ (v : Fin 2) (t : T),
  P (M.app (op ⦋0⦌) (ComposableArrows.mk₀ (v, (t : WithTop T)))))

omit hP in
/-- Maps to a slice with the same simplices are equal. -/
theorem slice_hom_ext {A : SSet.{u}} {α β : A ⟶ (slice P x : SSet.{u})}
    (h : ∀ (m : SimplexCategoryᵒᵖ) (a : A.obj m), (α.app m a).1.1 = (β.app m a).1.1) : α = β :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ Subtype.ext (Subtype.ext (h m a))

/-- The cylinder on chains in the slice on the vertices with a property. -/
def ofTopCylinderSlice : nerve T ⊗ Δ[1] ⟶ (slice P x : SSet.{u}) :=
  Subcomplex.lift (ofTopCylinder M hx) (by
    rintro m - ⟨z, rfl⟩
    exact ofTopCylinder_app_mem M hx hP z)

theorem ι₀_comp_ofTopCylinderSlice_app {f : WithTop T ⥤ Fin 2 × WithTop T}
    (hf₀ : ∀ t : T, f.obj t = (0, (t : WithTop T))) (hf₁ : f.obj ⊤ = (1, ⊤))
    {m : SimplexCategoryᵒᵖ} (t : (nerve T).obj m) :
    ((ι₀ ≫ ofTopCylinderSlice M hx hP).app m t).1.1 =
      M.app (op ⦋m.unop.len + 1⦌) (topChain t ⋙ f) :=
  ι_comp_ofTopCylinder_app M hx 0 hf₀ hf₁ t

theorem ι₁_comp_ofTopCylinderSlice_app {f : WithTop T ⥤ Fin 2 × WithTop T}
    (hf₀ : ∀ t : T, f.obj t = (1, (t : WithTop T))) (hf₁ : f.obj ⊤ = (1, ⊤))
    {m : SimplexCategoryᵒᵖ} (t : (nerve T).obj m) :
    ((ι₁ ≫ ofTopCylinderSlice M hx hP).app m t).1.1 =
      M.app (op ⦋m.unop.len + 1⦌) (topChain t ⋙ f) :=
  ι_comp_ofTopCylinder_app M hx 1 hf₀ hf₁ t

end SSet.overVertex

namespace FactorizationHomology.Mfld2Op

variable {s : Bool} {T : Type (u + 1)} [Preorder T]

theorem monotone_topIndicator :
    Monotone fun x : WithTop T => (x.recTopCoe 1 fun _ => 0 : Fin 2) := by
  intro a b hab
  induction b using WithTop.recTopCoe with
  | top => exact Fin.le_last _
  | coe b =>
    induction a using WithTop.recTopCoe with
    | top => exact absurd hab (WithTop.not_top_le_coe _)
    | coe a => exact le_rfl

theorem monotone_flatten :
    Monotone fun x : WithTop (WithTop T) => (x.recTopCoe ⊤ id : WithTop T) := by
  intro a b hab
  induction b using WithTop.recTopCoe with
  | top => exact le_top
  | coe b =>
    induction a using WithTop.recTopCoe with
    | top => exact absurd hab (WithTop.not_top_le_coe _)
    | coe a => exact WithTop.coe_le_coe.1 hab

/-- An end of the cylinder. -/
def endToCylinder (v : Fin 2) : WithTop T ⥤ Fin 2 × WithTop T :=
  Functor.prod' ((Functor.const _).obj v) (𝟭 _)

/-- The chains at the start of the cylinder continued by its last element. -/
def topToCylinder : WithTop T ⥤ Fin 2 × WithTop T :=
  Functor.prod' monotone_topIndicator.functor (𝟭 _)

/-- The chains at the start of the cylinder continued by the last elements of both ends. -/
def doubleTopToCylinder : WithTop (WithTop T) ⥤ Fin 2 × WithTop T :=
  Functor.prod' monotone_topIndicator.functor monotone_flatten.functor

variable {F G : WithTop T ⥤ Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
  (η : F ⟶ G)

/-- The chains of the cylinder of a natural transformation of diagrams of families. -/
def cylinderNerve : nerve (Fin 2 × WithTop T) ⟶ (Mfld2Op.{u} s).1 :=
  { app := fun _ ↦ ↾fun c ↦ c ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ η)
    naturality := fun _ _ _ ↦ rfl } ≫ CoherentNerve.ofNerve _

theorem cylinderNerve_app_mk₀ (p : Fin 2 × WithTop T) :
    (cylinderNerve η).app (op ⦋0⦌) (ComposableArrows.mk₀ p) =
      OperadicNerve.vertex ((Functor.uncurry.obj (ComposableArrows.mk₁ η)).obj p) :=
  CoherentNerve.vertex_ext rfl

/-- The second end of the cylinder is the second diagram. -/
theorem endToCylinder_one_comp :
    endToCylinder 1 ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ η) = G :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Category.id_comp _

/-- The first end of the cylinder is the first diagram. -/
theorem endToCylinder_zero_comp :
    endToCylinder 0 ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ η) = F :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Category.id_comp _

/-- The chains at the second end of the cylinder. -/
theorem cylinderNerve_app_end_one {m : ℕ} (c : ComposableArrows (WithTop T) m) :
    (cylinderNerve η).app (op ⦋m⦌) (c ⋙ endToCylinder 1) =
      (CoherentNerve.ofNerve _).app (op ⦋m⦌) (c ⋙ G) :=
  congrArg ((CoherentNerve.ofNerve _).app (op ⦋m⦌)) ((Functor.assoc _ _ _).trans
    (congrArg (c ⋙ ·) (endToCylinder_one_comp η)))

/-- The chains at the first end of the cylinder. -/
theorem cylinderNerve_app_end_zero {m : ℕ} (c : ComposableArrows (WithTop T) m) :
    (cylinderNerve η).app (op ⦋m⦌) (c ⋙ endToCylinder 0) =
      (CoherentNerve.ofNerve _).app (op ⦋m⦌) (c ⋙ F) :=
  congrArg ((CoherentNerve.ofNerve _).app (op ⦋m⦌)) ((Functor.assoc _ _ _).trans
    (congrArg (c ⋙ ·) (endToCylinder_zero_comp η)))

/-- The edge from the first end of the cylinder to the second. -/
theorem cylinderNerve_app_mk₁ {a : WithTop T} {c : ComposableArrows (Fin 2 × WithTop T) 1}
    (h₀ : c.obj 0 = (0, a)) (h₁ : c.obj 1 = (1, a)) :
    (cylinderNerve η).app (op ⦋1⦌) c = edge (η.app a) := by
  obtain rfl : c = ComposableArrows.mk₁ (X₀ := ((0 : Fin 2), a)) (X₁ := ((1 : Fin 2), a))
      (homOfLE (Fin.zero_le _), 𝟙 a) :=
    SSet.cylinderChain_ext fun i => by fin_cases i <;> assumption
  refine congrArg ((CoherentNerve.ofNerve _).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (η.app a ≫ ·) (G.map_id a)).trans (Category.comp_id _)

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  (Φ : PartialSection ((Mfld2Op.{u} s).2 ≫ toSegalNerve)
    (FinPtd.ofSegal.{u + 1} ⋙ straighten q) fun {_} _ ↦ True)
  (hcol : ∀ (x : (Mfld2Op.{u} s).1 _⦋0⦌) (c : SegalGamma)
    (h : vertexObj ((Mfld2Op.{u} s).2 ≫ toSegalNerve) x ⟶ c),
    SSet.IsColimitCylinder (sliceCocone _ (P := IsDisksVertex s) Φ x h) (vertexValue _ Φ x h))

omit η in
include hcol in
/-- A map of chains to the disks over a family which is given by a cofinal family of open disks
gives a colimit cocone. -/
theorem isColimitCylinder_of_val (hq : IsSymmetricMonoidal q)
    (Z : Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s))
    (φ : ∀ i, T →o DiscOpens (Z.2 i))
    (hφ : SSet.IsCofinal (Limits.Pi.lift fun i ↦ nerveMap (φ i).monotone.functor))
    {y : (Mfld2Op.{u} s).1 _⦋0⦌} (hy : y = OperadicNerve.vertex Z)
    (τ : nerve T ⟶ (slice (IsDisksVertex s) y : SSet.{u + 1}))
    (hτ : ∀ (m : SimplexCategoryᵒᵖ) (t : (nerve T).obj m), (τ.app m t).1.1 =
      (discsFamilyNerve Z φ).app (op ⦋m.unop.len + 1⦌) (SSet.topChain t))
    {c : SegalGamma} (h : vertexObj ((Mfld2Op.{u} s).2 ≫ toSegalNerve) y ⟶ c) :
    SSet.IsColimitCylinder (τ ▷ Δ[1] ≫ sliceCocone _ Φ y h) (vertexValue _ Φ y h) := by
  subst hy
  obtain rfl : τ = discsFamilyMap Z φ := SSet.overVertex.slice_hom_ext hτ
  have : SSet.Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj c) :=
    quasicategory_straightenObj hq.isCoCartesianFibration _
  exact ((isCofinal_discsFamilyMap Z φ hφ).isColimitCylinder_precomp_iff
    (Canon.RelativeExtension.ι₁_comp_sliceCocone Φ _ h)).2 (hcol _ c h)

omit hcol in
/-- The value of a cocone at a simplex of a slice at the start of the cylinder. -/
theorem exists_sliceCylinder_eq_mk {x : (Mfld2Op.{u} s).1 _⦋0⦌} {c : SegalGamma}
    (h : vertexObj ((Mfld2Op.{u} s).2 ≫ toSegalNerve) x ⟶ c) {m : SimplexCategoryᵒᵖ}
    (σ : (slice (IsDisksVertex s) x : SSet.{u + 1}).obj m) (a : (Δ[1] : SSet.{u + 1}).obj m)
    (ha : ∀ i, (SSet.stdSimplex.objEquiv a).toOrderHom i = 0) :
    ∃ k, (sliceCylinder ((Mfld2Op.{u} s).2 ≫ toSegalNerve) h).app m (σ, a) =
      Canon.RelativeExtension.mk _ ((SSet.overVertex.forget x).app m σ.1) k := by
  have hc : SSet.overVertex.collapseMap m.unop (SSet.stdSimplex.objEquiv a) =
      SSet.overVertex.initialFace m.unop :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => if_pos (ha i)))
  show ∃ k, (Canon.RelativeExtension.over _ c : SSet.{u + 1}).map
    (SSet.overVertex.collapseMap m.unop (SSet.stdSimplex.objEquiv a)).op _ = _
  rw [hc]
  exact ⟨_, Canon.RelativeExtension.map_mk _ _ _⟩

include hcol in
/-- A cylinder of families of open disks with invertible components, which ends at a cofinal
family of open disks, gives a colimit cocone along its start continued by its last family. -/
theorem isColimitCylinder_of_cylinder (hq : IsSymmetricMonoidal q)
    (Z : Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s))
    (φ : ∀ i, T →o DiscOpens (Z.2 i))
    (hφ : SSet.IsCofinal (Limits.Pi.lift fun i ↦ nerveMap (φ i).monotone.functor))
    (η : F ⟶ discsFamilyFunctor Z φ)
    (hF : ∀ t : T, IsDisksVertex s (OperadicNerve.vertex (F.obj t)))
    (hη : ∀ (t : T) (c : SegalGamma)
      (k : (baseChain ((Mfld2Op.{u} s).2 ≫ toSegalNerve) (edge (η.app t))).obj (Fin.last 1) ⟶ c),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c
        (Canon.RelativeExtension.mk _ (m := op ⦋1⦌) (edge (η.app t)) k) trivial)))
    {y : (Mfld2Op.{u} s).1 _⦋0⦌} (hy : y = OperadicNerve.vertex Z)
    (τ : nerve T ⟶ (slice (IsDisksVertex s) y : SSet.{u + 1}))
    (hτ : ∀ (m : SimplexCategoryᵒᵖ) (t : (nerve T).obj m), (τ.app m t).1.1 =
      (cylinderNerve η).app (op ⦋m.unop.len + 1⦌) (SSet.topChain t ⋙ topToCylinder))
    {c : SegalGamma} (h : vertexObj ((Mfld2Op.{u} s).2 ≫ toSegalNerve) y ⟶ c) :
    SSet.IsColimitCylinder (τ ▷ Δ[1] ≫ sliceCocone _ Φ y h) (vertexValue _ Φ y h) := by
  subst hy
  have hx : (cylinderNerve η).app (op ⦋0⦌) (ComposableArrows.mk₀ ((1 : Fin 2), (⊤ : WithTop T))) =
      OperadicNerve.vertex Z := cylinderNerve_app_mk₀ η _
  have hdisks : ∀ (v : Fin 2) (t : T),
      IsDisksVertex s ((cylinderNerve η).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (v, (t : WithTop T)))) :=
    fun v t => by
      rw [cylinderNerve_app_mk₀]
      fin_cases v
      · exact hF t
      · exact fun _ => isDiskUnion_discSurface _
  let H : nerve T ⊗ Δ[1] ⟶ (slice (IsDisksVertex s) (OperadicNerve.vertex Z) : SSet.{u + 1}) :=
    SSet.overVertex.ofTopCylinderSlice (cylinderNerve η) hx hdisks
  have e₁ : ∀ t : T, (topToCylinder (T := T)).obj t = (0, (t : WithTop T)) := fun _ => rfl
  have hH₀' : ∀ (m : SimplexCategoryᵒᵖ) (t : (nerve T).obj m),
      ((SSet.ι₀ ≫ H).app m t).1.1 = (τ.app m t).1.1 := fun m t =>
    (SSet.overVertex.ι₀_comp_ofTopCylinderSlice_app (cylinderNerve η) hx hdisks
      (f := topToCylinder) e₁ rfl t).trans (hτ m t).symm
  have hH₀ : SSet.ι₀ ≫ H = τ := SSet.overVertex.slice_hom_ext hH₀'
  have hH₁ : ∀ (m : SimplexCategoryᵒᵖ) (t : (nerve T).obj m), ((SSet.ι₁ ≫ H).app m t).1.1 =
      (discsFamilyNerve Z φ).app (op ⦋m.unop.len + 1⦌) (SSet.topChain t) := fun m t =>
    (SSet.overVertex.ι₁_comp_ofTopCylinderSlice_app (cylinderNerve η) hx hdisks
      (f := endToCylinder 1) (fun _ => rfl) rfl t).trans
        (cylinderNerve_app_end_one η (SSet.topChain t))
  have h₁ := isColimitCylinder_of_val Φ hcol hq Z φ hφ rfl (SSet.ι₁ ≫ H) hH₁ h
  rw [← hH₀]
  have : SSet.Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj c) :=
    quasicategory_straightenObj hq.isCoCartesianFibration _
  let k := sliceCocone ((Mfld2Op.{u} s).2 ≫ toSegalNerve) (P := IsDisksVertex s) Φ
    (OperadicNerve.vertex Z) h
  let z := vertexValue ((Mfld2Op.{u} s).2 ≫ toSegalNerve) Φ (OperadicNerve.vertex Z) h
  have hk : SSet.ι₁ ≫ k = SSet.const z := Canon.RelativeExtension.ι₁_comp_sliceCocone Φ _ h
  refine (SSet.isColimitCylinder_ends_iff H k hk fun t => ?_).2 h₁
  let σ := H.app (op ⦋1⦌) ((nerve T).σ 0 t, SSet.stdSimplex.objMk₁ 1)
  obtain ⟨k', hk'⟩ := exists_sliceCylinder_eq_mk h σ
    ((Δ[1] : SSet.{u + 1}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 0)) fun _ => rfl
  have he : (SSet.overVertex.forget (OperadicNerve.vertex Z)).app (op ⦋1⦌) σ.1 =
      edge (η.app (t.obj 0)) := by
    refine (NatTrans.naturality_apply (cylinderNerve η) _ _).symm.trans
      (cylinderNerve_app_mk₁ η ?_ ?_)
    · exact SSet.topCylinderChain_obj_castSucc _ 0
    · exact SSet.topCylinderChain_obj_castSucc _ 1
  have key : ∀ (e : (Mfld2Op.{u} s).1 _⦋1⦌) (_ : e = edge (η.app (t.obj 0)))
      (k' : (baseChain ((Mfld2Op.{u} s).2 ≫ toSegalNerve) e).obj (Fin.last 1) ⟶ c),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c
        (Canon.RelativeExtension.mk _ (m := op ⦋1⦌) e k') trivial)) := by
    rintro _ rfl k'
    exact hη (t.obj 0) c k'
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ (key _ he k')
  exact (Φ.val_congr hk' trivial trivial).symm

end FactorizationHomology.Mfld2Op
