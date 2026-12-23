/-
Pointed actions on arrows and on constant arrows.
-/
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowsFromDetection
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ArrowActions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ArrowTracks
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PointedExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.TrackExtension

/-!
# Pointed actions on arrows and on their constant arrows

Let the pointed actions on the arrows of `O` preserve the pairs with inert ends and push along
the edges with invertible starts.  Restricting them to the constant arrows is a trivial fibration
onto the pointed actions on `O`: the algebra part of an action extends along the tracks from the
starts, and then the whole along the tracks to the ends (compare Lurie, *Higher topos theory*,
4.3.2.15, and *Higher algebra*, 5.3.1).  So a final action on arrows restricts to a final one.

## Main results

* `FieldTheoryResults.DefectTriple.restrictToConstants`, `rlp_restrictToConstants`.
* `FieldTheoryResults.DefectTriple.isHomTerminal_restrictToConstants`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E O V : SSet.{u}} (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) (t : O ⟶ E) (B : E ⟶ V)

/-- The pointed actions on the arrows of `O`, along the targets. -/
abbrev arrowActions :
    ((ihom (nerve SmallFamily.{u} ⊗ arrowsFrom (𝟙 O))).obj V).Subcomplex :=
  pointedActions p q (arrowsFrom.π (𝟙 O) ≫ t) (inertArrows p t) (invertibleStarts O) B

/-- The pointed actions on `O`. -/
abbrev constantActions : ((ihom (nerve SmallFamily.{u} ⊗ O)).obj V).Subcomplex :=
  pointedActions p q t (inertOver p t) ∅ B

/-- Constant arrows at an inert edge have inert ends. -/
theorem idArrow_mem_inertArrows {l : O _⦋1⦌} (hl : l ∈ inertOver p t) :
    (arrowsFrom.idArrow (𝟙 O)).app _ l ∈ inertArrows p t :=
  ⟨(congrArg (fun φ : O ⟶ O => φ.app _ l ∈ inertOver p t) arrowsFrom.idArrow_base).mpr hl,
    (congrArg (fun φ : O ⟶ O => φ.app _ l ∈ inertOver p t) arrowsFrom.idArrow_π).mpr hl⟩

/-- An action on arrows, at the constant arrows, is one on the objects. -/
theorem isPointedAction_idArrow {g : nerve SmallFamily.{u} ⊗ arrowsFrom (𝟙 O) ⟶ V}
    (hg : IsPointedAction q (inertArrows p t) (invertibleStarts O) g) :
    IsPointedAction q (inertOver p t) ∅
      (nerve SmallFamily.{u} ◁ arrowsFrom.idArrow (𝟙 O) ≫ g) :=
  ⟨fun e _ hl he => hg.1 e _ (idArrow_mem_inertArrows p t hl) he, fun _ _ _ hl => hl.elim⟩

theorem range_restrictToConstants_le :
    Subcomplex.range (curry ((nerve SmallFamily.{u} ◁ arrowsFrom.idArrow (𝟙 O)) ▷ _ ≫
      uncurry (arrowActions p q t B).ι)) ≤ constantActions p q t B := by
  refine range_curry_le_relativeSections _ ?_ ?_ fun y => ?_
  · rw [Category.assoc, uncurry_relativeSections_comp, whiskerRight_fst_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% arrowsFrom.idArrow_π,
      Category.id_comp]
  · have e : lift (SSet.const (nerveEquiv.symm smallModule.{u})) (𝟙 O) ▷ _ ≫
        (nerve SmallFamily.{u} ◁ arrowsFrom.idArrow (𝟙 O)) ▷
          (arrowActions p q t B : SSet.{u}) =
        arrowsFrom.idArrow (𝟙 O) ▷ _ ≫
          lift (SSet.const (nerveEquiv.symm smallModule.{u})) (𝟙 (arrowsFrom (𝟙 O))) ▷ _ := by
      ext n x <;> rfl
    rw [reassoc_of% e, whiskerRight_uncurry_relativeSections, whiskerRight_fst_assoc,
      Category.assoc, reassoc_of% arrowsFrom.idArrow_π, Category.id_comp]
  · refine (congrArg (IsPointedAction q _ _) ?_).mpr
      (isPointedAction_idArrow p q t (relativeSections_vertex y).1)
    ext n x
    rfl

/-- Restriction of actions on arrows to the constant arrows. -/
def restrictToConstants :
    (arrowActions p q t B : SSet.{u}) ⟶ (constantActions p q t B : SSet.{u}) :=
  Subcomplex.lift _ (range_restrictToConstants_le p q t B)

/-- The family of restricted actions. -/
theorem whiskerLeft_restrictToConstants :
    (nerve SmallFamily.{u} ⊗ O) ◁ restrictToConstants p q t B ≫
        uncurry (constantActions p q t B).ι =
      (nerve SmallFamily.{u} ◁ arrowsFrom.idArrow (𝟙 O)) ▷ _ ≫
        uncurry (arrowActions p q t B).ι := by
  rw [← uncurry_natural_left, restrictToConstants, Subcomplex.lift_ι, uncurry_curry]

variable [IsSymmetricMonoidal q] {p q t B}

/-- **A family of actions on the constant arrows and one on all arrows over a simplicial subset
of the parameters extend to a family of actions on arrows.** -/
theorem exists_arrowActions_extension [Quasicategory O] (hp : InnerFibration p)
    (hB : ∀ e : E _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (B.app _ e))
    {T : SSet.{u}} [Quasicategory T] (T' : T.Subcomplex)
    (h : (nerve SmallFamily.{u} ⊗ O) ⊗ T ⟶ V)
    (hhq : h ≫ q = fst _ _ ≫ nerve SmallFamily.{u} ◁ t ≫ smashProj smallEnvelope p)
    (hhB : smallModuleLine O ▷ T ≫ h = fst _ _ ≫ t ≫ B)
    (hhP : ∀ τ, IsPointedAction q (inertOver p t) ∅ (lift (𝟙 _) (SSet.const τ) ≫ h))
    (g : (nerve SmallFamily.{u} ⊗ arrowsFrom (𝟙 O)) ⊗ (T' : SSet.{u}) ⟶ V)
    (hgq : g ≫ q = fst _ _ ≫
      nerve SmallFamily.{u} ◁ (arrowsFrom.π (𝟙 O) ≫ t) ≫ smashProj smallEnvelope p)
    (hgB : smallModuleLine (arrowsFrom (𝟙 O)) ▷ _ ≫ g =
      fst _ _ ≫ (arrowsFrom.π (𝟙 O) ≫ t) ≫ B)
    (hgP : ∀ τ, IsPointedAction q (inertArrows p t) (invertibleStarts O)
      (lift (𝟙 _) (SSet.const τ) ≫ g))
    (hgh : (nerve SmallFamily.{u} ◁ arrowsFrom.idArrow (𝟙 O)) ▷ _ ≫ g =
      (nerve SmallFamily.{u} ⊗ O) ◁ T'.ι ≫ h) :
    ∃ f : (nerve SmallFamily.{u} ⊗ arrowsFrom (𝟙 O)) ⊗ T ⟶ V,
      f ≫ q = fst _ _ ≫
        nerve SmallFamily.{u} ◁ (arrowsFrom.π (𝟙 O) ≫ t) ≫ smashProj smallEnvelope p ∧
      smallModuleLine (arrowsFrom (𝟙 O)) ▷ _ ≫ f = fst _ _ ≫ (arrowsFrom.π (𝟙 O) ≫ t) ≫ B ∧
      (∀ τ, IsPointedAction q (inertArrows p t) (invertibleStarts O)
        (lift (𝟙 _) (SSet.const τ) ≫ f)) ∧
      (nerve SmallFamily.{u} ⊗ arrowsFrom (𝟙 O)) ◁ T'.ι ≫ f = g ∧
      (nerve SmallFamily.{u} ◁ arrowsFrom.idArrow (𝟙 O)) ▷ T ≫ f = h := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory E := quasicategory_of_innerFibration p
  have : Quasicategory V := quasicategory_of_innerFibration q
  let A : SSet.{u} := arrowsFrom (𝟙 O)
  have : Quasicategory A := arrowsFrom.quasicategory_arrowsFrom
  let c : O ⟶ A := arrowsFrom.idArrow (𝟙 O)
  let b : A ⟶ O := arrowsFrom.base (𝟙 O)
  let L : SSet.{u} := A ⊗ T
  have : Quasicategory L := quasicategory_tensorObj _ T
  let C : A.Subcomplex := Subcomplex.range c
  let L₀ : L.Subcomplex := C.unionProd T'
  let tL : L ⟶ E := fst _ _ ≫ arrowsFrom.π (𝟙 O) ≫ t
  let S : SSet.{u} := nerve SmallFamily.{u}
  -- the given data glued
  let U₁ : (S ⊗ L).Subcomplex := C.preimage (snd _ _ ≫ fst _ _)
  let U₂ : (S ⊗ L).Subcomplex := T'.preimage (snd _ _ ≫ snd _ _)
  let m₁ : (U₁ : SSet.{u}) ⟶ (S ⊗ O) ⊗ T :=
    lift (lift (U₁.ι ≫ fst _ _) (U₁.ι ≫ snd _ _ ≫ fst _ _ ≫ b)) (U₁.ι ≫ snd _ _ ≫ snd _ _)
  let m₂ : (U₂ : SSet.{u}) ⟶ (S ⊗ A) ⊗ (T' : SSet.{u}) :=
    lift (lift (U₂.ι ≫ fst _ _) (U₂.ι ≫ snd _ _ ≫ fst _ _))
      (Subcomplex.lift (U₂.ι ≫ snd _ _ ≫ snd _ _) (by rintro n _ ⟨x, rfl⟩; exact x.2))
  have hcb : ∀ {n} (o : O.obj n), b.app n (c.app n o) = o := fun {n} o =>
    congrArg (fun φ : O ⟶ O => φ.app n o) arrowsFrom.idArrow_base
  have hcπ : ∀ {n} (o : O.obj n), (arrowsFrom.π (𝟙 O)).app n (c.app n o) = o := fun {n} o =>
    congrArg (fun φ : O ⟶ O => φ.app n o) arrowsFrom.idArrow_π
  obtain ⟨k, hk₁, hk₂⟩ := exists_desc_sup U₁ U₂ (m₁ ≫ h) (m₂ ≫ g) fun n x h₁ h₂ => by
    obtain ⟨e, l, τ⟩ := x
    obtain ⟨o, (ho : c.app n o = l)⟩ := h₁
    subst ho
    refine Eq.trans ?_ (congrArg (fun φ => φ.app n ((e, o), (⟨τ, h₂⟩ : (T' : SSet.{u}).obj n)))
      hgh).symm
    exact congrArg (fun v => h.app n ((e, v), τ)) (hcb o)
  let inU : S ⊗ (L₀ : SSet.{u}) ⟶ ((U₁ ⊔ U₂ : (S ⊗ L).Subcomplex) : SSet.{u}) :=
    Subcomplex.lift (S ◁ L₀.ι) (by
      rintro n _ ⟨⟨e, ⟨⟨l, τ⟩, hl⟩⟩, rfl⟩
      exact ((Subcomplex.mem_unionProd_iff _ _ _).1 hl).symm)
  let g₀ : S ⊗ (L₀ : SSet.{u}) ⟶ V := inU ≫ k
  have hg₁ : ∀ n (e : S.obj n) (o : O.obj n) (τ : T.obj n) hm,
      g₀.app n (e, (⟨(c.app n o, τ), hm⟩ : (L₀ : SSet.{u}).obj n)) = h.app n ((e, o), τ) :=
    fun n e o τ _ => (hk₁ n (e, (c.app n o, τ)) ⟨o, rfl⟩).trans
      (congrArg (fun v => h.app n ((e, v), τ)) (hcb o))
  have hg₂ : ∀ n (e : S.obj n) (l : A.obj n) (τ : (T' : SSet.{u}).obj n) hm,
      g₀.app n (e, (⟨(l, τ.1), hm⟩ : (L₀ : SSet.{u}).obj n)) = g.app n ((e, l), τ) :=
    fun n e l τ _ => hk₂ n (e, (l, τ.1)) τ.2
  have hg₀q : g₀ ≫ q = S ◁ L₀.ι ≫ smallProj tL p := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨e, ⟨⟨l, τ⟩, hl⟩⟩ => ?_
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hl with hT | ⟨o, rfl⟩
    · exact (congrArg (fun v => q.app n v) (hg₂ n e l ⟨τ, hT⟩ _)).trans
        (congrArg (fun φ => φ.app n ((e, l), (⟨τ, hT⟩ : (T' : SSet.{u}).obj n))) hgq)
    · refine (congrArg (fun v => q.app n v) (hg₁ n e o τ _)).trans
        ((congrArg (fun φ => φ.app n ((e, o), τ)) hhq).trans ?_)
      exact (congrArg (fun v => (smashProj smallEnvelope p).app n (e, t.app n v)) (hcπ o)).symm
  have hg₀B : smallModuleLine (L₀ : SSet.{u}) ≫ g₀ = L₀.ι ≫ tL ≫ B := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨⟨l, τ⟩, hl⟩ => ?_
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hl with hT | ⟨o, rfl⟩
    · exact (hg₂ n _ l ⟨τ, hT⟩ hl).trans
        (congrArg (fun φ => φ.app n (l, (⟨τ, hT⟩ : (T' : SSet.{u}).obj n))) hgB)
    · refine (hg₁ n _ o τ hl).trans ((congrArg (fun φ => φ.app n (o, τ)) hhB).trans ?_)
      exact (congrArg (fun v => B.app n (t.app n v)) (hcπ o)).symm
  have hinert : ∀ o : O _⦋0⦌, O.σ 0 o ∈ inertOver p t := fun o =>
    (congrArg (IsCoCartesianEdge p) (σ_naturality_apply t 0 o)).mpr
      (isCoCartesianEdge_σ hp (t.app _ o))
  have hends : ∀ l : A _⦋0⦌, A.σ 0 l ∈ inertArrows p t := fun l =>
    ⟨(congrArg (· ∈ inertOver p t) (σ_naturality_apply b 0 l)).mpr (hinert _),
      (congrArg (· ∈ inertOver p t) (σ_naturality_apply (arrowsFrom.π (𝟙 O)) 0 l)).mpr
        (hinert _)⟩
  have hg₀c : ∀ (e : S _⦋1⦌) (l : (L₀ : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge moduleEnvelope ((smallInclusion ≫ nerveMap splitInclusion).app _ e) →
        IsCoCartesianEdge q (g₀.app _ (e, (L₀ : SSet.{u}).σ 0 l)) := by
    rintro e ⟨⟨l, τ⟩, hl⟩ he
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hl with hT | ⟨o, rfl⟩
    · refine (congrArg (IsCoCartesianEdge q) ?_).mpr ((hgP ⟨τ, hT⟩).1 e _ (hends l) he)
      refine (hg₂ _ e (A.σ 0 l) ((T' : SSet.{u}).σ 0 ⟨τ, hT⟩) _).trans ?_
      exact congrArg (fun v => g.app (op ⦋1⦌) ((e, A.σ 0 l), v))
        (InfinityCat.const_app_one (A := S ⊗ A) (K := (T' : SSet.{u}))
          (⟨τ, hT⟩ : (T' : SSet.{u}) _⦋0⦌) (e, A.σ 0 l)).symm
    · refine (congrArg (IsCoCartesianEdge q) ?_).mpr ((hhP τ).1 e _ (hinert o) he)
      have hm : (c.app _ (O.σ 0 o), T.σ 0 τ) ∈ L₀.obj (op ⦋1⦌) :=
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨O.σ 0 o, rfl⟩)
      refine (congrArg (g₀.app (op ⦋1⦌)) (Prod.ext rfl (Subtype.ext
        (Prod.ext (σ_naturality_apply c 0 o).symm rfl)) :
          (e, (L₀ : SSet.{u}).σ 0 ⟨(c.app _ o, τ), hl⟩) =
            (e, (⟨_, hm⟩ : (L₀ : SSet.{u}) _⦋1⦌)))).trans ((hg₁ _ e _ _ hm).trans ?_)
      exact congrArg (fun v => h.app (op ⦋1⦌) ((e, O.σ 0 o), v))
        (InfinityCat.const_app_one (A := S ⊗ O) τ (e, O.σ 0 o)).symm
  -- the algebra part, along the tracks from the starts
  let alg : SSet.{u} := (smallAlgebra.{u} : SSet.{u})
  let gA : alg ⊗ (L₀ : SSet.{u}) ⟶ V := smallAlgebra.ι ▷ _ ≫ g₀
  let W : SSet.{u} := alg ⊗ L
  let toStarts : L ⟶ (L₀ : SSet.{u}) := Subcomplex.lift ((b ≫ c) ▷ T) (by
    rintro n _ ⟨⟨l, τ⟩, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨b.app n l, rfl⟩))
  let sL : L ⊗ Δ[1] ⟶ L :=
    lift (lift (snd _ _) (fst _ _ ≫ fst _ _) ≫ startTracks O) (fst _ _ ≫ snd _ _)
  have hkeepA : Subcomplex.range ((alg ◁ L₀.ι) ▷ Δ[1] ≫
      lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ sL) ≫ snd _ _) ≤ L₀ := by
    rintro n _ ⟨⟨⟨e, ⟨⟨l, τ⟩, hl⟩⟩, s⟩, rfl⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hl with hT | ⟨o, rfl⟩
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hT)
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨o,
        (congrArg (fun φ => φ.app n (s, o)) (idArrow_startTracks O)).symm⟩)
  let H : W ⊗ Δ[1] ⟶ W :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ sL)
  let H₀ : (alg ⊗ (L₀ : SSet.{u})) ⊗ Δ[1] ⟶ alg ⊗ (L₀ : SSet.{u}) :=
    lift (fst _ _ ≫ fst _ _) (Subcomplex.lift _ hkeepA)
  have : Mono (alg ◁ L₀.ι) := SSet.mono_whiskerLeft alg L₀.ι
  obtain ⟨a, haq, hai, hac⟩ := exists_extension_along_tracks hq
    (smallAlgebra.ι ▷ L ≫ smallProj tL p) (alg ◁ L₀.ι) (alg ◁ toStarts) H H₀
    (by
      refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨e, l, τ⟩ => ?_
      exact congrArg (fun v => (e, (v, τ)))
        (congrArg (fun φ => φ.app n l) (endIncl_zero_startTracks O)))
    (by
      refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨e, l, τ⟩ => ?_
      exact congrArg (fun v => (e, (v, τ)))
        (congrArg (fun φ => φ.app n l) (endIncl_one_startTracks O)))
    (by ext n x <;> rfl)
    gA (by
      refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨e, l⟩ => ?_
      exact congrArg (fun φ => φ.app n (e.1, l)) hg₀q)
    (fun w => by
      obtain ⟨x, ⟨⟨l, τ⟩, hl⟩⟩ := w
      have hx : IsAlgebraFamily (nerveEquiv x.1).obj := x.2 (𝟙 _)
      let l₁ : A _⦋1⦌ := (startTracks O).app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), A.σ 0 l)
      have hb₁ : b.app _ l₁ = O.σ 0 (b.app _ l) :=
        (congrArg (fun φ => φ.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), A.σ 0 l))
          (startTracks_base O)).trans (σ_naturality_apply b 0 l)
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hl with hT | ⟨o, rfl⟩
      · have hM : l₁ ∈ invertibleStarts O := (congrArg O.IsInvertibleEdge hb₁).mpr
          ⟨(Edge.InvStruct.invStructId (b.app _ l)).ofEq rfl⟩
        refine (congrArg (IsCoCartesianEdge q) ?_).mpr
          ((hgP ⟨τ, hT⟩).2 (nerveEquiv x.1) hx l₁ hM)
        refine (component_eq_app_σ _ _).trans ?_
        refine Eq.trans ?_ ((hg₂ _ (S.σ 0 x.1) l₁ ((T' : SSet.{u}).σ 0 ⟨τ, hT⟩)
          ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (T'.map _ hT)))).trans ?_)
        · rfl
        · refine congrArg (g.app (op ⦋1⦌)) (Prod.ext
            (Prod.ext (congrArg (fun v => S.σ 0 v) (nerveEquiv.symm_apply_apply x.1).symm) rfl) ?_)
          exact (InfinityCat.const_app_one (A := S ⊗ A) (K := (T' : SSet.{u}))
            (⟨τ, hT⟩ : (T' : SSet.{u}) _⦋0⦌)
            ((nerve SmallFamily.{u}).σ 0 (nerveEquiv.symm (nerveEquiv x.1)), l₁)).symm
      · refine (congrArg (IsCoCartesianEdge q) ?_).mpr
          (isCoCartesianEdge_σ hq.1 (gA.app _ (x, ⟨(c.app _ o, τ), hl⟩)))
        refine (component_eq_app_σ _ _).trans (Eq.trans ?_ (σ_naturality_apply gA 0 _))
        refine congrArg (gA.app (op ⦋1⦌)) (Prod.ext rfl (Subtype.ext (Prod.ext ?_ rfl)))
        refine (congrArg (fun v => (startTracks O).app (op ⦋1⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), v)) (σ_naturality_apply c 0 o).symm).trans ?_
        exact (congrArg (fun φ => φ.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
          O.σ 0 o)) (idArrow_startTracks O)).trans (σ_naturality_apply c 0 o))
  have hag : smallAlgebra.ι ▷ (L₀ : SSet.{u}) ≫ g₀ = alg ◁ L₀.ι ≫ a := hai.symm
  let N : Set (L _⦋1⦌) := {l | l.1 ∈ inertArrows p t ∧ l.2 ∈ Set.range (T.σ (0 : Fin 1))}
  have hstart : ∀ (e : S _⦋1⦌) (l : A _⦋1⦌) (τ : T _⦋0⦌) hm,
      g₀.app _ (e, (⟨(c.app _ (b.app _ l), T.σ 0 τ), hm⟩ : (L₀ : SSet.{u}) _⦋1⦌)) =
        (lift (𝟙 _) (SSet.const τ) ≫ h).app _ (e, b.app _ l) := fun e l τ hm =>
    (hg₁ _ e _ _ hm).trans (congrArg (fun v => h.app (op ⦋1⦌) ((e, b.app _ l), v))
      (InfinityCat.const_app_one (A := S ⊗ O) τ (e, b.app _ l)).symm)
  have ha : ∀ (e : alg _⦋1⦌), ∀ l ∈ N,
      IsCoCartesianEdge moduleEnvelope ((smallInclusion ≫ nerveMap splitInclusion).app _ e.1) →
        IsCoCartesianEdge q (a.app _ (e, l)) := by
    rintro e ⟨l, τ₁⟩ ⟨hl, τ, rfl⟩ he
    refine hac _ ((congrArg (IsCoCartesianEdge q) ?_).mpr ((hhP τ).1 e.1 _ hl.1 he))
    exact hstart e.1 l τ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨b.app _ l, rfl⟩))
  -- the extension along the tracks to the ends
  let HL : Δ[1] ⊗ L ⟶ L :=
    lift ((Δ[1] : SSet.{u}) ◁ fst _ _ ≫ endTracks O) (snd _ _ ≫ snd _ _)
  obtain ⟨f₀, hfq, hfB, hfa, hfg, hfN⟩ := exists_pointed_extension (t := tL) (p := p) L₀ HL
    (by
      refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨l, τ⟩ => ?_
      exact congrArg (fun v => (v, τ)) (congrArg (fun φ => φ.app n l) (endIncl_zero_endTracks O)))
    (by
      rintro n _ ⟨⟨s, ⟨⟨l, τ⟩, hl⟩⟩, rfl⟩
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hl with hT | ⟨o, rfl⟩
      · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hT)
      · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨o,
          (congrArg (fun φ => φ.app n (s, o)) (idArrow_endTracks O)).symm⟩))
    (by
      rintro n _ ⟨⟨l, τ⟩, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨(arrowsFrom.π (𝟙 O)).app n l,
        (congrArg (fun φ => φ.app n l) (endIncl_one_endTracks O)).symm⟩))
    (by
      refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨s, l, τ⟩ => ?_
      exact congrArg (t.app n) (congrArg (fun φ => φ.app n (s, l)) (endTracks_π O)))
    N (fun l => ⟨hends l.1, l.2, rfl⟩) B (fun l hl => hB _ hl.1.2)
    g₀ hg₀q hg₀B hg₀c a haq hag ha
  let f : (S ⊗ A) ⊗ T ⟶ V := (α_ S A T).hom ≫ f₀
  refine ⟨f, ?_, ?_, fun τ => ⟨fun e l hl he => ?_, fun x hx l hl => ?_⟩, ?_, ?_⟩
  · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨⟨e, l⟩, τ⟩ => ?_
    exact congrArg (fun φ => φ.app n (e, (l, τ))) hfq
  · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨l, τ⟩ => ?_
    exact congrArg (fun φ => φ.app n (l, τ)) hfB
  · refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hfN e (l, T.σ 0 τ) ⟨hl, τ, rfl⟩ he)
    exact congrArg (fun v => f₀.app (op ⦋1⦌) (e, (l, v)))
      (InfinityCat.const_app_one (A := S ⊗ A) τ (e, l))
  · let x₁ : S _⦋1⦌ := S.σ 0 (nerveEquiv.symm x)
    have hx₁ : nerveEquiv.symm x ∈ smallAlgebra.obj (op ⦋0⦌) :=
      mem_smallAlgebra fun _ => hx
    let xa : alg _⦋1⦌ := alg.σ 0 ⟨nerveEquiv.symm x, hx₁⟩
    refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hac (xa, (l, T.σ 0 τ))
      ((congrArg (IsCoCartesianEdge q) (hstart x₁ l τ
        ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨b.app _ l, rfl⟩)))).mpr ?_))
    · refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋1⦌) (xa, (l, T.σ 0 τ))) hfa)
      exact congrArg (fun v => f₀.app (op ⦋1⦌) (x₁, (l, v)))
        (InfinityCat.const_app_one (A := S ⊗ A) τ (x₁, l))
    · obtain ⟨I⟩ := hl
      let j : O ⟶ V :=
        lift (SSet.const (nerveEquiv.symm x)) (𝟙 O) ≫ lift (𝟙 _) (SSet.const τ) ≫ h
      refine (congrArg (IsCoCartesianEdge q) ?_).mp
        (isCoCartesianEdge_of_isInvertibleEdge hq.1 ((Edge.mk' (b.app _ l)).map j)
          ⟨(I.map j).ofEq rfl⟩)
      exact congrArg (fun v => (lift (𝟙 _) (SSet.const τ) ≫ h).app (op ⦋1⦌) (v, b.app _ l))
        (InfinityCat.const_app_one (A := O) (K := S) (nerveEquiv.symm x) (b.app _ l))
  · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨⟨e, l⟩, τ⟩ => ?_
    exact (congrArg (fun φ => φ.app n (e, (⟨(l, τ.1), (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl τ.2)⟩ : (L₀ : SSet.{u}).obj n))) hfg).trans (hg₂ n e l τ _)
  · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨⟨e, o⟩, τ⟩ => ?_
    exact (congrArg (fun φ => φ.app n (e, (⟨(c.app n o, τ), (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inr ⟨o, rfl⟩)⟩ : (L₀ : SSet.{u}).obj n))) hfg).trans (hg₁ n e o τ _)

/-- **Restriction to the constant arrows is a trivial fibration.** -/
theorem rlp_restrictToConstants [Quasicategory O] (hp : InnerFibration p)
    (hB : ∀ e : E _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (B.app _ e)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (restrictToConstants p q t B) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} n
  let Y := arrowActions p q t B
  let Z := constantActions p q t B
  let g := uncurry (σ ≫ Y.ι)
  let h := uncurry (τ ≫ Z.ι)
  obtain ⟨f, hfq, hfB, hfP, hfg, hfh⟩ := exists_arrowActions_extension hp hB ∂Δ[n] h
    (by
      simp only [h]
      rw [uncurry_natural_left, Category.assoc, uncurry_relativeSections_comp,
        whiskerLeft_fst_assoc])
    (by
      simp only [h]
      rw [uncurry_natural_left, ← whisker_exchange_assoc, whiskerRight_uncurry_relativeSections,
        whiskerLeft_fst_assoc])
    (fun v => by
      simp only [h]
      rw [uncurry_natural_left, lift_whiskerLeft_assoc, const_comp]
      exact (relativeSections_vertex (τ.app _ v)).1)
    g
    (by
      simp only [g]
      rw [uncurry_natural_left, Category.assoc, uncurry_relativeSections_comp,
        whiskerLeft_fst_assoc])
    (by
      simp only [g]
      rw [uncurry_natural_left, ← whisker_exchange_assoc, whiskerRight_uncurry_relativeSections,
        whiskerLeft_fst_assoc])
    (fun v => by
      simp only [g]
      rw [uncurry_natural_left, lift_whiskerLeft_assoc, const_comp]
      exact (relativeSections_vertex (σ.app _ v)).1)
    (by
      simp only [g, h]
      rw [uncurry_natural_left, uncurry_natural_left, ← whisker_exchange_assoc,
        ← whiskerLeft_restrictToConstants, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, sq.w])
  refine ⟨⟨⟨Subcomplex.lift (curry f) (range_curry_le_relativeSections f hfq hfB hfP), ?_, ?_⟩⟩⟩
  · rw [← cancel_mono Y.ι, Category.assoc, Subcomplex.lift_ι, ← curry_natural_left, hfg]
    exact curry_uncurry _
  · refine (cancel_mono Z.ι).1 (uncurry_injective ?_)
    rw [Category.assoc, uncurry_natural_left, uncurry_natural_left,
      whiskerLeft_restrictToConstants, whisker_exchange_assoc, ← uncurry_natural_left,
      Subcomplex.lift_ι, uncurry_curry, hfh]

/-- **A final action on arrows restricts to a final action on the objects.** -/
theorem isHomTerminal_restrictToConstants [Quasicategory O] (hp : InnerFibration p)
    (hB : ∀ e : E _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (B.app _ e))
    {y : (arrowActions p q t B : SSet.{u}) _⦋0⦌}
    (hy : IsHomTerminal (arrowActions p q t B : SSet.{u}) y) :
    IsHomTerminal (constantActions p q t B : SSet.{u}) ((restrictToConstants p q t B).app _ y) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (arrowActions p q t B : SSet.{u}) := quasicategory_relativeSections
  have : Quasicategory (constantActions p q t B : SSet.{u}) := quasicategory_relativeSections
  have hy' := (isStronglyFinal_iff_isHomTerminal y).2 hy
  refine (isStronglyFinal_iff_isHomTerminal _).1 fun n σ hσ => ?_
  let i : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
    SSet.const (boundaryVertex n (Fin.last (n + 1)))
  have : IsSplitMono i :=
    ⟨⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  obtain ⟨σ', hiσ, hσ'⟩ := exists_lift_of_rlp_mono (rlp_restrictToConstants hp hB) i
    (SSet.const y) σ (by rw [const_comp, const_comp, hσ])
  obtain ⟨τ', hτ'⟩ := hy' n σ' (by
    have e := congrArg (fun φ => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hiσ
    refine Eq.trans ?_ (e.trans (InfinityCat.const_app_vertex (X := (Δ[0] : SSet.{u})) y _))
    exact congrArg (σ'.app (op ⦋0⦌))
      (InfinityCat.const_app_vertex (X := (Δ[0] : SSet.{u})) (boundaryVertex n (Fin.last (n + 1)))
        (stdSimplex.obj₀Equiv.symm 0)).symm)
  exact ⟨τ' ≫ restrictToConstants p q t B, by rw [reassoc_of% hτ', hσ']⟩

end FieldTheoryResults.DefectTriple

end
