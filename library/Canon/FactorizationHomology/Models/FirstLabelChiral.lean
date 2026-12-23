import Canon.FactorizationHomology.Models.CubeMonoidColimit
import Canon.FactorizationHomology.Models.FirstLabelPush
import Canon.Lemmas.FactorizationHomology.FramedOperadCubes
import Canon.Lemmas.FactorizationHomology.MfldOperad
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# The chiral homology of the monoid of first labels

The monoid `Option Bool` of first labels is not commutative.  In sets its chiral homology of a
framed 1-manifold is the set of classes of labelled unions of intervals in the manifold, a union
being identified with a larger one in which it lies after pushing the labels forward.  This is a
functor on framed 1-manifolds and unions of intervals, it is the algebra on the latter, and its
value on every manifold is the colimit over the intervals in it.

## Main definitions and results

* `FactorizationHomology.FirstLabel.Value`, `valueMap`: the sets and their maps.
* `FactorizationHomology.FirstLabel.homologyMap`: the map of underlying ∞-categories.
* `FactorizationHomology.FirstLabel.isChiralHomologyFunctor_homologyMap`: it is chiral homology.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Topology
  InfinityCat

noncomputable section

/-- Maps into the nerve of a category that agree on edges are equal. -/
theorem InfinityCat.hom_ext_of_edges {K : SSet.{1}} {D : Type 1} [Category.{0} D]
    {φ ψ : K ⟶ nerve D} (h : ∀ e : K _⦋1⦌, φ.app _ e = ψ.app _ e) : φ = ψ := by
  have hv : ∀ v : K _⦋0⦌, φ.app _ v = ψ.app _ v := fun v => by
    have hv' : ∀ χ : K ⟶ nerve D, χ.app _ v = (nerve D).δ 1 (χ.app _ (K.σ 0 v)) := fun χ =>
      (congrArg (χ.app _) (K.δ_comp_σ_succ_apply (i := (0 : Fin 1)) v)).symm.trans
        (SSet.δ_naturality_apply χ (n := 0) 1 _)
    rw [hv' φ, hv' ψ, h]
  ext d x
  induction d using Opposite.rec with | _ d
  induction d using SimplexCategory.rec with | _ m
  apply (StrictSegal.ofIsStrictSegal (nerve D)).spineInjective
  change (nerve D).spine m _ = (nerve D).spine m _
  refine (spine_map_app φ x).symm.trans (Eq.trans ?_ (spine_map_app ψ x))
  apply SSet.Path.ext
  · funext i
    exact hv _
  · funext i
    exact h _

namespace FactorizationHomology

namespace FirstLabel

/-- The unions of intervals in a piece, with labels. -/
abbrev Labelled (P : Piece 1) : Type :=
  Σ k : ℕ, Emb1 (Sum.inl k : Piece 1) P × (Fin k → Option Bool)

/-- A labelled union of intervals lies in another one, whose labels are its pushed forward
labels. -/
def Step (P : Piece 1) (u v : Labelled P) : Prop :=
  ∃ φ : Emb1 (Sum.inl u.1 : Piece 1) (Sum.inl v.1),
    Joined u.2.1 (v.2.1.comp φ) ∧ v.2.2 = pushLabels φ u.2.2

/-- The sets of the homology: labels for a union of intervals, classes of labelled unions of
intervals for a manifold. -/
def Value (P : Piece 1) : Type :=
  match P with
  | Sum.inl k => Fin k → Option Bool
  | Sum.inr M => Quot (Step (Sum.inr M))

theorem joined_comp_left {P Q R : Piece 1} (e : Emb1 Q R) {g g' : Emb1 P Q} (h : Joined g g') :
    Joined (e.comp g) (e.comp g') :=
  h.map (f := fun g => e.comp g)
    ((Emb1.continuous_comp _ _ _).comp (Continuous.prodMk_right e))

theorem joined_comp_right {P Q R : Piece 1} {e e' : Emb1 Q R} (h : Joined e e') (g : Emb1 P Q) :
    Joined (e.comp g) (e'.comp g) :=
  h.map (f := fun e => e.comp g)
    ((Emb1.continuous_comp _ _ _).comp (Continuous.prodMk_left g))

/-- The class of a labelled union of intervals in a manifold. -/
def classOf {M : FramedManifold 1} {k : ℕ} (g : Emb1 (Sum.inl k : Piece 1) (Sum.inr M))
    (c : Fin k → Option Bool) : Value (Sum.inr M) :=
  Quot.mk _ ⟨k, g, c⟩

theorem classOf_comp {M : FramedManifold 1} {k l : ℕ}
    (g : Emb1 (Sum.inl l : Piece 1) (Sum.inr M)) (φ : Emb1 (Sum.inl k : Piece 1) (Sum.inl l))
    (c : Fin k → Option Bool) : classOf (g.comp φ) c = classOf g (pushLabels φ c) :=
  Quot.sound ⟨φ, Joined.refl _, rfl⟩

theorem classOf_eq_of_joined {M : FramedManifold 1} {k : ℕ}
    {g g' : Emb1 (Sum.inl k : Piece 1) (Sum.inr M)} (h : Joined g g')
    (c : Fin k → Option Bool) : classOf g c = classOf g' c :=
  Quot.sound ⟨Emb1.id _, by rwa [Emb1.comp_id], (pushLabels_id c).symm⟩

/-- The map of an embedding. -/
def valueMap {P Q : Piece 1} (e : Emb1 P Q) (x : Value P) : Value Q :=
  match P, Q, e, x with
  | Sum.inl _, Sum.inl _, e, c => pushLabels e c
  | Sum.inl _, Sum.inr _, e, c => classOf e c
  | Sum.inr _, Sum.inl _, e, q => Quot.lift (fun u => pushLabels (e.comp u.2.1) u.2.2)
      (fun u v ⟨φ, hj, hc⟩ => by
        rw [pushLabels_eq_of_joined (joined_comp_left e hj), ← Emb1.comp_assoc, pushLabels_comp,
          hc]
        rfl) q
  | Sum.inr _, Sum.inr _, e, q => Quot.map (fun u => ⟨u.1, e.comp u.2.1, u.2.2⟩)
      (fun u v ⟨φ, hj, hc⟩ => ⟨φ, by
        show Joined (e.comp u.2.1) ((e.comp v.2.1).comp φ)
        rw [Emb1.comp_assoc]
        exact joined_comp_left e hj, hc⟩) q

theorem valueMap_id (P : Piece 1) (x : Value P) : valueMap (Emb1.id P) x = x :=
  match P, x with
  | Sum.inl _, c => pushLabels_id c
  | Sum.inr _, q => Quot.inductionOn q fun ⟨_, g, c⟩ =>
      congrArg (fun g' => classOf g' c) (Emb1.id_comp g)

theorem valueMap_comp {P Q R : Piece 1} (e' : Emb1 Q R) (e : Emb1 P Q) (x : Value P) :
    valueMap (e'.comp e) x = valueMap e' (valueMap e x) :=
  match P, Q, R, e', e, x with
  | Sum.inl _, Sum.inl _, Sum.inl _, e', e, c => congrFun (pushLabels_comp e e') c
  | Sum.inl _, Sum.inl _, Sum.inr _, e', e, c => classOf_comp e' e c
  | Sum.inl _, Sum.inr _, Sum.inl _, _, _, _ => rfl
  | Sum.inl _, Sum.inr _, Sum.inr _, _, _, _ => rfl
  | Sum.inr _, Sum.inl _, Sum.inl _, e', e, q => Quot.inductionOn q fun ⟨_, g, c⟩ =>
      (congrArg (fun z => pushLabels z c) (Emb1.comp_assoc e' e g)).trans
        (congrFun (pushLabels_comp (e.comp g) e') c)
  | Sum.inr _, Sum.inl _, Sum.inr _, e', e, q => Quot.inductionOn q fun ⟨_, g, c⟩ =>
      (congrArg (fun z => classOf z c) (Emb1.comp_assoc e' e g)).trans
        (classOf_comp e' (e.comp g) c)
  | Sum.inr _, Sum.inr _, Sum.inl _, e', e, q => Quot.inductionOn q fun ⟨_, g, c⟩ =>
      congrArg (fun z => pushLabels z c) (Emb1.comp_assoc e' e g)
  | Sum.inr _, Sum.inr _, Sum.inr _, e', e, q => Quot.inductionOn q fun ⟨_, g, c⟩ =>
      congrArg (fun z => classOf z c) (Emb1.comp_assoc e' e g)

theorem valueMap_eq_of_joined {P Q : Piece 1} {e e' : Emb1 P Q} (h : Joined e e')
    (x : Value P) : valueMap e x = valueMap e' x :=
  match P, Q, e, e', h, x with
  | Sum.inl _, Sum.inl _, _, _, h, c => congrFun (pushLabels_eq_of_joined h) c
  | Sum.inl _, Sum.inr _, _, _, h, c => classOf_eq_of_joined h c
  | Sum.inr _, Sum.inl _, _, _, h, q => Quot.inductionOn q fun ⟨_, g, c⟩ =>
      congrFun (pushLabels_eq_of_joined (joined_comp_right h g)) c
  | Sum.inr _, Sum.inr _, _, _, h, q => Quot.inductionOn q fun ⟨_, g, c⟩ =>
      classOf_eq_of_joined (joined_comp_right h g) c

/-- The homology as a functor on pieces and framed embeddings. -/
def valueFunctor : EmbClass.Obj.{1} (EmbClass.all 1) ⥤ Type where
  obj a := Value a.down.1
  map f := ↾(valueMap f.1)
  map_id a := by ext x; exact valueMap_id _ x
  map_comp f g := by ext x; exact valueMap_comp g.1 f.1 x

theorem isConstantOnEdges_valueFunctor : CoherentNerve.IsConstantOnEdges valueFunctor := by
  intro a b e
  obtain ⟨f, hf⟩ : ∃ f, f = (SimplicialCategory.homEquiv' a b).symm
      ((SimplicialCategory.sHom a b).δ 1 e) := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f', f' = (SimplicialCategory.homEquiv' a b).symm
      ((SimplicialCategory.sHom a b).δ 0 e) := ⟨_, rfl⟩
  have hj : Joined f f' := (exists_edge_toSSet_iff_joined (TopCat.of (a ⟶ b)) f f').1
    ⟨e, by rw [hf, ← EmbClass.homEquiv'_eq, Equiv.apply_symm_apply]; rfl,
      by rw [hf', ← EmbClass.homEquiv'_eq, Equiv.apply_symm_apply]; rfl⟩
  rw [← hf, ← hf']
  ext x
  exact valueMap_eq_of_joined (hj.map (f := fun f : a ⟶ b => f.1) continuous_subtype_val) x

/-- The map of nerves given by the functor. -/
def nerveValue : SimplicialNerve (EmbClass.Obj.{1} (EmbClass.all 1)) ⟶ nerve Type where
  app d := ↾fun S => CoherentNerve.toNerveApp isConstantOnEdges_valueFunctor d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_valueFunctor g.unop S

/-- The map from the nerve of pieces to the underlying ∞-category of families of pieces. -/
def toUnderlying : SimplicialNerve (EmbClass.Obj.{1} (EmbClass.all 1)) ⟶
    (underlying (FrOp.proj.{1} 1) : SSet.{1}) :=
  Subcomplex.lift (EmbClass.nerveMap (EmbClass.all 1)) (by
    rintro d _ ⟨T, rfl⟩
    exact (range_nerveMap_all d).le ⟨T, rfl⟩)

theorem isIso_toUnderlying : IsIso toUnderlying := by
  have : ∀ d, IsIso (toUnderlying.app d) := fun d =>
    (isIso_iff_bijective _).2 ⟨fun T T' h => EmbClass.nerveMap_app_injective _ d
      (congrArg Subtype.val h),
      fun S => ((range_nerveMap_all d).ge S.2).imp fun T hT => Subtype.ext hT⟩
  exact NatIso.isIso_of_isIso_app _

/-- The underlying ∞-category of families of pieces is the nerve of pieces. -/
def underlyingNerveIso : SimplicialNerve (EmbClass.Obj.{1} (EmbClass.all 1)) ≅
    (underlying (FrOp.proj.{1} 1) : SSet.{1}) :=
  @asIso _ _ _ _ toUnderlying isIso_toUnderlying

/-- Topological chiral homology with coefficients in the monoid of first labels. -/
def homologyMap :
    (underlying (FrOp.proj.{1} 1) : SSet.{1}) ⟶ (underlying TypeProd.proj : SSet.{1}) :=
  underlyingNerveIso.inv ≫ nerveValue ≫ TypeProd.underlyingIso.hom

/-- The map of types that the edge of an embedding goes to. -/
theorem inv_app_edge {P Q : Piece 1} (e : Emb1 P Q)
    (E : (underlying (FrOp.proj.{1} 1) : SSet.{1}) _⦋1⦌)
    (hE : E.1 = (FrOp.ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom e))) :
    (underlyingNerveIso.inv ≫ nerveValue).app _ E =
      ComposableArrows.mk₁ (↾(valueMap e) : Value P ⟶ Value Q) := by
  let a : EmbClass.Obj.{1} (EmbClass.all 1) := ⟨⟨P, trivial⟩⟩
  let b : EmbClass.Obj.{1} (EmbClass.all 1) := ⟨⟨Q, trivial⟩⟩
  let f : a ⟶ b := ⟨e, trivial⟩
  have hE' : E = underlyingNerveIso.hom.app _
      ((CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :=
    Subtype.ext (hE.trans (EmbClass.nerveMap_app_edge (EmbClass.all 1) f).symm)
  rw [hE', ← CategoryTheory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id_assoc]
  exact (CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_valueFunctor 1 _).trans
    (CoherentNerve.mk₁_comp f valueFunctor)

/-- On the edge of an embedding the homology is the map of that embedding. -/
theorem homologyMap_app_edge {P Q : Piece 1} (e : Emb1 P Q)
    (E : (underlying (FrOp.proj.{1} 1) : SSet.{1}) _⦋1⦌)
    (hE : E.1 = (FrOp.ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom e))) :
    (homologyMap.app _ E).1 = (nerveMap TypeProd.single).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (↾(valueMap e) : Value P ⟶ Value Q)) :=
  congrArg (fun w => (nerveMap TypeProd.single).app (op ⦋1⦌) w) (inv_app_edge e E hE)

/-- On the unions of intervals the homology is the algebra. -/
theorem homologyMap_comp_cubes :
    Subcomplex.homOfLE (show CubeUnions.{1} 1 ≤ underlying (FrOp.proj 1) from inf_le_left) ≫
        homologyMap ≫ (underlying TypeProd.proj).ι =
      Subcomplex.homOfLE cubeUnions_le_cubeFamilies ≫ algebra := by
  refine hom_ext_of_edges fun e => ?_
  obtain ⟨k, l, φ, hφ, he⟩ : ∃ (k l : ℕ) (φ : Emb1 (Sum.inl k : Piece 1) (Sum.inl l)),
      φ.IsRect ∧ e.1 = (FrOp.ofNerve 1).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (FrFam.singleHom φ)) := by
    obtain ⟨T, hT⟩ := (range_nerveMap_rect (op ⦋1⦌)).ge e.2
    obtain ⟨a, b, f, rfl⟩ : ∃ (a b : EmbClass.Obj.{1} (EmbClass.rect 1)) (f : a ⟶ b),
        T = (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
      ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ T⟩
    rw [EmbClass.nerveMap_app_edge] at hT
    obtain ⟨⟨P, hP⟩⟩ := a
    obtain ⟨⟨Q, hQ⟩⟩ := b
    rcases P with k | M
    · rcases Q with l | M'
      · exact ⟨k, l, f.1, f.2, hT.symm⟩
      · exact hQ.elim
    · exact hP.elim
  refine (homologyMap_app_edge φ _ he).trans (Eq.symm ?_)
  let f := rectHom φ hφ
  have h1 : (Subcomplex.homOfLE cubeUnions_le_cubeFamilies).app _ e = RectFam.nerveIso.hom.app _
      ((CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :=
    Subtype.ext (he.trans (RectFam.nerveMap_app_edge f).symm)
  refine (congrArg (algebra.app _) h1).trans ?_
  rw [← CategoryTheory.comp_apply, ← NatTrans.comp_app, nerveIso_hom_comp_algebra]
  refine (nerveLabel_app_edge f).trans ?_
  refine Eq.trans ?_ (nerveMap_app_mk₁ TypeProd.single
    (↾(valueMap φ) : Value (Sum.inl k) ⟶ Value (Sum.inl l))).symm
  refine congrArg (ComposableArrows.mk₁ (X₀ := cubesFunctor.obj (RectFam.cubes fun _ : Fin 1 => k))
    (X₁ := cubesFunctor.obj (RectFam.cubes fun _ : Fin 1 => l))) ?_
  refine TypeProd.hom_ext (funext fun (i : Fin 1) => ?_) fun (j : Fin 1) x => ?_
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    rfl
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  have hx : x = fun _ _ => x (0 : Fin 1) rfl := funext fun (i : Fin 1) => funext fun hi => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    rfl
  rw [hx]
  exact pushLabels_eq_cubesFunctor φ hφ _

open IsChiralHomology in
/-- The value at a manifold is the colimit of the algebra over the intervals in it. -/
theorem isColimitCocone_homologyMap (G : FramedManifold 1) :
    IsColimitCocone (IsChiralHomology.cubesCocone G ≫ homologyMap)
      (homologyMap.app _ (IsChiralHomology.pieceVertex (Sum.inr G))) := by
  let h₀ : (cubesOver.{1} G : SSet.{1}) ⊗ Δ[1] ⟶ nerve Type :=
    cubesCocone G ≫ underlyingNerveIso.inv ≫ nerveValue
  let x₀ : (nerve Type) _⦋0⦌ :=
    (underlyingNerveIso.inv ≫ nerveValue).app _ (pieceVertex (Sum.inr G))
  suffices H : IsColimitCocone h₀ x₀ by
    exact H.comp_iso TypeProd.underlyingIso
  have h1 : ι₁ ≫ cubesCocone.{1} G = SSet.const (pieceVertex (Sum.inr G)) := by
    change ι₁ ≫ ((cubesOver G).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  have h0 : ι₀ ≫ cubesCocone.{1} G = (cubesOver G).ι ≫ altSliceOver.forget _ := by
    change ι₀ ≫ ((cubesOver G).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone]
  have hx₀ : ι₁ ≫ h₀ = SSet.const x₀ := by
    rw [show ι₁ ≫ h₀ = (ι₁ ≫ cubesCocone G) ≫ underlyingNerveIso.inv ≫ nerveValue from
      (Category.assoc _ _ _).symm, h1, const_comp]
  have hxv : x₀ = nerveEquiv.symm (Value (Sum.inr G)) := by
    have hE : pieceVertex.{1} (Sum.inr G : Piece 1) = underlyingNerveIso.hom.app _
        ((CoherentNerve.ofNerve _).app (op ⦋0⦌) (nerveEquiv.symm
          (⟨⟨Sum.inr G, trivial⟩⟩ : EmbClass.Obj.{1} (EmbClass.all 1)))) :=
      Subtype.ext (FrOp.vertex_family ((EmbClass.nerveMap (EmbClass.all 1)).app _
        ((CoherentNerve.ofNerve _).app (op ⦋0⦌) (nerveEquiv.symm
          (⟨⟨Sum.inr G, trivial⟩⟩ : EmbClass.Obj.{1} (EmbClass.all 1))))))
    change (underlyingNerveIso.inv ≫ nerveValue).app _ _ = _
    rw [hE, ← CategoryTheory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id_assoc]
    exact (CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_valueFunctor 0 _).trans
      (ComposableArrows.ext₀ rfl)
  obtain ⟨a, α, ha, hα, -⟩ := exists_legs_of_cocone h₀ rfl x₀ hx₀
  obtain rfl : Value (Sum.inr G) = a := nerveEquiv.symm.injective (hxv.symm.trans ha)
  rw [hxv]
  replace hx₀ := hx₀.trans (congrArg SSet.const hxv)
  refine (isColimitCocone_nerve_iff_of_legs h₀ rfl hx₀ hα).2 fun b β hβ => ?_
  have key1 : ∀ (k : ℕ) (g : Emb1 (Sum.inl k : Piece 1) (Sum.inr G)),
      ∃ hT : nerveEquiv ((ι₀ ≫ h₀).app _ (cubeVertex G g)) = Value (Sum.inl k),
        ∀ x, α (cubeVertex G g) x = classOf g (cast hT x) := by
    intro k g
    have hleg : h₀.app _ (((cubesOver.{1} G : SSet.{1}).σ 0 (cubeVertex G g),
        SSet.yonedaEquiv (𝟙 Δ[1])) : ((cubesOver.{1} G : SSet.{1}) ⊗ Δ[1]) _⦋1⦌) =
          ComposableArrows.mk₁ (↾(valueMap g) : Value (Sum.inl k) ⟶ Value (Sum.inr G)) :=
      (congrArg ((underlyingNerveIso.inv ≫ nerveValue).app _)
        (cubesCocone_app_cubeVertex G g)).trans (inv_app_edge g _ rfl)
    obtain ⟨hA, hB, hx⟩ := cast_apply_of_mk₁_eq ((hα (cubeVertex G g)).symm.trans hleg)
    exact ⟨hA, fun x => hx x⟩
  choose hT hαT using key1
  let γ : ∀ k : ℕ, Emb1 (Sum.inl k : Piece 1) (Sum.inr G) → (Fin k → Option Bool) → b :=
    fun k g c => β (cubeVertex G g) (cast (hT k g).symm c)
  have key2 : ∀ (k l : ℕ) (φ : Emb1 (Sum.inl k : Piece 1) (Sum.inl l))
      (g' : Emb1 (Sum.inl k : Piece 1) (Sum.inr G))
      (g : Emb1 (Sum.inl l : Piece 1) (Sum.inr G)) (c : Fin k → Option Bool),
      Joined g' (g.comp φ) → γ k g' c = γ l g (pushLabels φ c) := by
    intro k l φ g' g c hg
    obtain ⟨ρ, hρ, hj⟩ := φ.exists_isRect_joined
    obtain ⟨E, hE⟩ := exists_edge_cubeVertex G ρ hρ g' g (hg.trans (joined_comp_left g hj))
    have h2 : (ι₀ ≫ h₀).app _ E.edge = ComposableArrows.mk₁
        (↾(valueMap ρ) : Value (Sum.inl k) ⟶ Value (Sum.inl l)) := by
      refine (congrArg ((underlyingNerveIso.inv ≫ nerveValue).app _)
        (congrArg (fun ψ : (cubesOver.{1} G : SSet.{1}) ⟶ _ => ψ.app _ E.edge) h0)).trans
          (inv_app_edge ρ _ hE)
    obtain ⟨hA, hB, hx⟩ := cast_apply_of_mk₁_eq ((mk₁_homEquiv_map (ι₀ ≫ h₀) E).trans h2)
    have h4 := congrArg (fun ψ => ψ (cast (hT k g').symm c)) (hβ E)
    have h5 : nerve.homEquiv (E.map (ι₀ ≫ h₀)) (cast (hT k g').symm c) =
        cast (hT l g).symm (pushLabels ρ c) := by
      have h6 : cast hB (nerve.homEquiv (E.map (ι₀ ≫ h₀)) (cast (hT k g').symm c)) =
          pushLabels ρ c :=
        (hx (cast (hT k g').symm c)).trans
          (congrArg (fun z => pushLabels ρ z) (cast_cast_self hA _ c))
      exact (cast_cast_self (hT l g).symm hB _).symm.trans
        (congrArg (cast (hT l g).symm) h6)
    rw [pushLabels_eq_of_joined hj]
    change β (cubeVertex G g') _ = β (cubeVertex G g) _
    rw [← h5]
    exact h4.symm
  let f : Value (Sum.inr G) → b := Quot.lift (fun u => γ u.1 u.2.1 u.2.2)
    fun u v ⟨φ, hj, hc⟩ => by
      rw [hc]
      exact key2 u.1 v.1 φ u.2.1 v.2.1 u.2.2 hj
  have hfα : ∀ v, α v ≫ ↾f = β v := by
    intro v
    obtain ⟨k, g, rfl⟩ := exists_eq_cubeVertex G v
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (congrArg f (hαT k g x)).trans (congrArg (fun z => β (cubeVertex G g) z)
      (cast_cast_self (hT k g).symm (hT k g) x))
  refine ⟨↾f, hfα, fun f' hf' => ConcreteCategory.hom_ext _ _ fun q => ?_⟩
  refine Quot.inductionOn q fun u => ?_
  obtain ⟨k, g, c⟩ := u
  have e1 : α (cubeVertex G g) (cast (hT k g).symm c) = classOf g c :=
    (hαT k g _).trans (congrArg (classOf g) (cast_cast_self (hT k g) (hT k g).symm c))
  refine (congrArg f' e1.symm).trans ?_
  exact congrArg (fun ψ => ψ (cast (hT k g).symm c)) (hf' (cubeVertex G g))

/-- **A chiral homology functor of a monoid that is not commutative.**  The classes of labelled
unions of intervals are topological chiral homology with coefficients in the monoid of first
labels, as a functor of the framed 1-manifold. -/
theorem isChiralHomologyFunctor_homologyMap :
    IsChiralHomologyFunctor TypeProd.proj algebra homologyMap :=
  ⟨TypeProd.isSymmetricMonoidal_proj, isSymMonFunctor_algebra, homologyMap_comp_cubes,
    isColimitCocone_homologyMap⟩


end FirstLabel

end FactorizationHomology
