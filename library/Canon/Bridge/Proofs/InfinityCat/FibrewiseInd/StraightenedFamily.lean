import Canon.InfinityFoundations.CoCartesianFibrationCategory.Proofs
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.FibrewiseInd.IntervalTransport
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.LeftStraighten.FamilyCategoryMaps

/-!
# Transformations of the infinity-category of infinity-categories applied to families

A transformation of the identity of `CatInfty` to an endofunctor acts on coCartesian fibrations:
straightening a family, composing with the endofunctor and unstraightening gives a family with a
map from the given one that is, on each fibre, the component of the transformation, and whose
transports are values of the endofunctor.  Straightening is applied over the product of the base
with an interval, so that only its clauses on fibres, transports and base change are used.

## Main results

* `InfinityCat.exists_family_of_transformation`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite
open InfinityFoundations CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

/-- The functors at edges with equal underlying simplices differ by the identifications of their
ends. -/
theorem CatInfty.functor_hom_eq {x y x' y' : CatInfty.{u} _⦋0⦌} (e : Edge x y) (e' : Edge x' y')
    (hx : x = x') (hy : y = y') (he : e.edge = e'.edge) :
    (CatInfty.functor e).hom = eqToHom (congrArg (fun z => (CatInfty.obj z).obj) hx) ≫
      (CatInfty.functor e').hom ≫
        eqToHom (congrArg (fun z => (CatInfty.obj z).obj) hy.symm) := by
  subst hx hy
  obtain rfl : e = e' := Edge.ext he
  simp

/-- An identification of infinity-categories is an equivalence. -/
theorem isEquivalence_eqToHom_obj {x y : CatInfty.{u} _⦋0⦌} (h : x = y) :
    IsEquivalence (eqToHom (congrArg (fun z => (CatInfty.obj z).obj) h)) :=
  have := (CatInfty.obj x).property
  have := (CatInfty.obj y).property
  isEquivalence_of_isIso_map _

variable {φ : CatInfty.{u} ⊗ Δ[1] ⟶ CatInfty.{u}}

/-- The component of a transformation of the identity at a vertex. -/
def identityComponentEdge (hφ : ι₀ ≫ φ = 𝟙 CatInfty.{u}) (x : CatInfty.{u} _⦋0⦌) :
    Edge x ((ι₁ ≫ φ).app _ x) :=
  Edge.mk (φ.app _ (CatInfty.{u}.σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))))
    ((δ_naturality_apply φ 1 _).symm.trans
      ((congrArg (φ.app _) (Prod.ext (δ_comp_σ_succ_apply (i := (0 : Fin 1)) x)
        (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hφ _) x)))
    ((δ_naturality_apply φ 0 _).symm.trans
      (congrArg (φ.app _) (Prod.ext (δ_comp_σ_self_apply (i := (0 : Fin 1)) x)
        (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))))

/-- An edge of `S` in the lift of `S` to the next universe. -/
abbrev liftedEdge {S : SSet.{u}} {s t : S _⦋0⦌} (a : Edge s t) :
    Edge (X := SSet.uliftFunctor.{u + 1, u}.obj S) (ULift.up s) (ULift.up t) :=
  Edge.mk (ULift.up a.edge) (congrArg ULift.up a.src_eq) (congrArg ULift.up a.tgt_eq)

/-- An equivalence of quasicategories has an inverse up to natural equivalence. -/
theorem IsEquivalence.exists_natEquiv_inverse {A B : SSet.{u}} {F : A ⟶ B} (h : IsEquivalence F) :
    ∃ G : B ⟶ A, IsEquivalence G ∧ NatEquiv (G ≫ F) (𝟙 B) := by
  obtain ⟨hA, hB, G, h₁, h₂⟩ := h
  exact ⟨G, ⟨hB, hA, F, h₂.symm, h₁.symm⟩, natEquiv_of_areNaturallyEquivalent h₂⟩

/-- A natural equivalence of maps between quasicategories has invertible values at vertices. -/
theorem exists_invertible_edge_of_natEquiv {A B : SSet.{u}} [Quasicategory A] [Quasicategory B]
    {f g : A ⟶ B} (h : NatEquiv f g) (a : A _⦋0⦌) :
    ∃ i : Edge (f.app _ a) (g.app _ a), B.IsInvertibleEdge i.edge := by
  obtain ⟨H, rfl, rfl, hH⟩ := areNaturallyEquivalent_of_natEquiv h
  obtain ⟨I⟩ := (hH a).nonempty_invStruct
  exact ⟨Edge.mk _ (δ_one_component H a) (δ_zero_component H a), ⟨I.ofEq rfl⟩⟩

/-- An equivalence reaches every vertex by an invertible edge. -/
theorem IsEquivalence.exists_invertible_edge {A B : SSet.{u}} {F : A ⟶ B} (h : IsEquivalence F)
    (b : B _⦋0⦌) : ∃ (a : A _⦋0⦌) (i : Edge b (F.app _ a)), B.IsInvertibleEdge i.edge := by
  obtain ⟨_, _, G, -, hG⟩ := h
  obtain ⟨i, hi⟩ := exists_invertible_edge_of_natEquiv
    (natEquiv_of_areNaturallyEquivalent hG.symm) b
  exact ⟨G.app _ b, i, hi⟩

/-- Maps over a base compose on fibres. -/
theorem fibreMap_comp {S A B D : SSet.{u}} {p : A ⟶ S} {q : B ⟶ S} {r : D ⟶ S} (f : A ⟶ B)
    (g : B ⟶ D) (hf : f ≫ q = p) (hg : g ≫ r = q) (s : S _⦋0⦌) :
    fibreMap (p := p) (q := r) (f ≫ g) (by rw [Category.assoc, hg, hf]) s =
      fibreMap f hf s ≫ fibreMap g hg s := by
  rw [← cancel_mono (fibre r s).ι]
  simp

variable {S X : SSet.{u}}

/-- The family of a transformation, from a straightened family over the product of the base with
the interval. -/
theorem exists_family_of_restrictions {p : X ⟶ S} (hφ : ι₀ ≫ φ = 𝟙 CatInfty.{u})
    (F : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u})
    {G : SSet.uliftFunctor.{u + 1, u}.obj (S ⊗ Δ[1]) ⟶ CatInfty.{u}}
    (hG₀ : SSet.uliftFunctor.{u + 1, u}.map (ι₀ : S ⟶ S ⊗ Δ[1]) ≫ G = F)
    (hG₁ : SSet.uliftFunctor.{u + 1, u}.map (ι₁ : S ⟶ S ⊗ Δ[1]) ≫ G = F ≫ ι₁ ≫ φ)
    (hGv : ∀ s : S _⦋0⦌, G.app _ (ULift.up (baseIntervalEdge s).edge) =
      (identityComponentEdge hφ (F.app _ (ULift.up s))).edge)
    {W W₀ W₁ : SSet.{u}} {r : W ⟶ S ⊗ Δ[1]} (hr : IsCoCartesianFibration r) {t₀ : W₀ ⟶ W}
    {q₀ : W₀ ⟶ S} (sq₀ : IsPullback t₀ q₀ r ι₀) {t₁ : W₁ ⟶ W} {q₁ : W₁ ⟶ S}
    (sq₁ : IsPullback t₁ q₁ r ι₁) {g : X ⟶ W₀} (hg : g ≫ q₀ = p)
    (hgc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q₀ (g.app _ e))
    (hge : ∀ s, IsEquivalence (fibreMap g hg s))
    (α : ∀ x : (S ⊗ Δ[1] : SSet.{u}) _⦋0⦌,
      (CatInfty.obj (G.app _ (ULift.up x))).obj ⟶ (fibre r x : SSet.{u}))
    (hα : ∀ x, IsEquivalence (α x))
    (hαe : ∀ (x y : (S ⊗ Δ[1] : SSet.{u}) _⦋0⦌) (a : Edge x y),
      (∃ P, IsAssociatedFunctor r a P) ∧
        ∀ P, IsAssociatedFunctor r a P → NatEquiv (α x ≫ P)
          ((CatInfty.functor ((liftedEdge a).map G)).hom ≫ α y)) :
    ∃ (Z : SSet.{u}) (q : Z ⟶ S) (i : X ⟶ Z) (h : i ≫ q = p)
      (F : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u})
      (b : ∀ s : S _⦋0⦌, (CatInfty.obj ((F ≫ ι₁ ≫ φ).app _ (ULift.up s))).obj ⟶
        (fibre q s : SSet.{u})),
      IsCoCartesianFibration q ∧
      (∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (i.app _ e)) ∧
      (∀ s, IsEquivalence (b s) ∧
        ∃ a : (fibre p s : SSet.{u}) ⟶ (CatInfty.obj (F.app _ (ULift.up s))).obj,
          IsEquivalence a ∧ NatEquiv (fibreMap i h s)
            (a ≫ (CatInfty.functor (identityComponentEdge hφ (F.app _ (ULift.up s)))).hom ≫ b s)) ∧
      ∀ (s t : S _⦋0⦌) (e : Edge s t) (P : (fibre q s : SSet.{u}) ⟶ fibre q t),
        IsAssociatedFunctor q e P → NatEquiv (b s ≫ P)
          ((CatInfty.functor ((liftedEdge e).map (F ≫ ι₁ ≫ φ))).hom ≫ b t) := by
  obtain ⟨k, hk, hkp, hkP⟩ := exists_map_of_interval hr sq₀ sq₁
  have hG₁' : ∀ s : S _⦋0⦌,
      G.app _ (ULift.up ((ι₁ : S ⟶ S ⊗ Δ[1]).app _ s)) = (F ≫ ι₁ ≫ φ).app _ (ULift.up s) :=
    fun s => congrArg (fun m : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u} => m.app _ (ULift.up s)) hG₁
  let b : ∀ s : S _⦋0⦌, (CatInfty.obj ((F ≫ ι₁ ≫ φ).app _ (ULift.up s))).obj ⟶
      (fibre q₁ s : SSet.{u}) := fun s =>
    eqToHom (congrArg (fun z => (CatInfty.obj z).obj) (hG₁' s).symm) ≫
      α ((ι₁ : S ⟶ S ⊗ Δ[1]).app _ s) ≫ (fibreIsoOfIsPullback sq₁ s).inv
  have hq₀ := IsCoCartesianFibration.of_isPullback sq₀ hr
  have hq₁ := IsCoCartesianFibration.of_isPullback sq₁ hr
  have := hr.1
  have := hq₀.1
  have := hq₁.1
  refine ⟨W₁, q₁, g ≫ k, by rw [Category.assoc, hk, hg], F, b, hq₁,
    fun e he => hkp _ (hgc _ he), fun s => ⟨?_, ?_⟩, fun s t e P hP => ?_⟩
  · exact (isEquivalence_eqToHom_obj (hG₁' s).symm).comp ((hα _).comp (isEquivalence_of_isIso_map _))
  · -- the fibre of the map
    have h₀ : G.app _ (ULift.up ((ι₀ : S ⟶ S ⊗ Δ[1]).app _ s)) = F.app _ (ULift.up s) :=
      congrArg (fun m : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u} => m.app _ (ULift.up s)) hG₀
    obtain ⟨β, hβe, hβ⟩ := (hα ((ι₀ : S ⟶ S ⊗ Δ[1]).app _ s)).exists_natEquiv_inverse
    obtain ⟨⟨P, hP⟩, hαP⟩ := hαe _ _ (baseIntervalEdge s)
    refine ⟨fibreMap g hg s ≫ (fibreIsoOfIsPullback sq₀ s).hom ≫ β ≫
        eqToHom (congrArg (fun z => (CatInfty.obj z).obj) h₀),
      (hge s).comp ((isEquivalence_of_isIso_map _).comp (hβe.comp (isEquivalence_eqToHom_obj h₀))),
      ?_⟩
    rw [fibreMap_comp g k hg hk s]
    have h₁ := natEquiv_comp_left (fibreMap g hg s)
      (natEquiv_comp_right (hkP s P hP) (fibreIsoOfIsPullback sq₁ s).inv)
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h₁
    refine natEquiv_trans (natEquiv_symm h₁) ?_
    simp only [Category.assoc]
    refine natEquiv_comp_left _ (natEquiv_comp_left _ ?_)
    have h₃ := natEquiv_symm (natEquiv_comp_right hβ (P ≫ (fibreIsoOfIsPullback sq₁ s).inv))
    rw [Category.id_comp, Category.assoc] at h₃
    refine natEquiv_trans h₃ ?_
    have h₂ := natEquiv_comp_left β
      (natEquiv_comp_right (hαP P hP) (fibreIsoOfIsPullback sq₁ s).inv)
    rw [CatInfty.functor_hom_eq ((liftedEdge (baseIntervalEdge s)).map G)
      (identityComponentEdge hφ (F.app _ (ULift.up s))) h₀
      (hG₁' s) (hGv s)] at h₂
    simp only [Category.assoc, b] at h₂ ⊢
    exact h₂
  · -- the transports
    obtain ⟨⟨P', hP'⟩, hαP⟩ := hαe _ _ (e.map (ι₁ : S ⟶ S ⊗ Δ[1]))
    obtain ⟨T, hT, hT₀, hT₁⟩ := hP'.of_isPullback sq₁ e
    have huniq := Straightening.natEquiv_comp_of_transformation hq₁ hP hT (β := 𝟙 _)
      (hT₀.trans (Category.id_comp _).symm) hT₁
    rw [Category.id_comp] at huniq
    refine natEquiv_trans (natEquiv_comp_left _ huniq) ?_
    have h₂ := natEquiv_comp_left
      (eqToHom (congrArg (fun z => (CatInfty.obj z).obj) (hG₁' s).symm))
      (natEquiv_comp_right (hαP P' hP') (fibreIsoOfIsPullback sq₁ t).inv)
    rw [CatInfty.functor_hom_eq ((liftedEdge (e.map (ι₁ : S ⟶ S ⊗ Δ[1]))).map G)
      ((liftedEdge e).map (F ≫ ι₁ ≫ φ)) (hG₁' s) (hG₁' t)
      (congrArg (fun m : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u} => m.app _ (ULift.up e.edge)) hG₁)] at h₂
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.inv_hom_id_assoc, b] using h₂

/-- **A transformation of the identity of `CatInfty` acts on families.** -/
theorem exists_family_of_transformation {p : X ⟶ S} (hp : IsCoCartesianFibration p)
    (hφ : ι₀ ≫ φ = 𝟙 CatInfty.{u}) :
    ∃ (Z : SSet.{u}) (q : Z ⟶ S) (i : X ⟶ Z) (h : i ≫ q = p)
      (F : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u})
      (b : ∀ s : S _⦋0⦌, (CatInfty.obj ((F ≫ ι₁ ≫ φ).app _ (ULift.up s))).obj ⟶
        (fibre q s : SSet.{u})),
      IsCoCartesianFibration q ∧
      (∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (i.app _ e)) ∧
      (∀ s, IsEquivalence (b s) ∧
        ∃ a : (fibre p s : SSet.{u}) ⟶ (CatInfty.obj (F.app _ (ULift.up s))).obj,
          IsEquivalence a ∧ NatEquiv (fibreMap i h s)
            (a ≫ (CatInfty.functor (identityComponentEdge hφ (F.app _ (ULift.up s)))).hom ≫ b s)) ∧
      ∀ (s t : S _⦋0⦌) (e : Edge s t) (P : (fibre q s : SSet.{u}) ⟶ fibre q t),
        IsAssociatedFunctor q e P → NatEquiv (b s ≫ P)
          ((CatInfty.functor ((liftedEdge e).map (F ≫ ι₁ ≫ φ))).hom ≫ b t) := by
  obtain ⟨E, hE, hnat, -, hdata⟩ := exists_coCartesianStraightening_proved.{u}
  have := InfinityCat.Straightening.quasicategory_catInfty.{u}
  have := Straightening.quasicategory_coCartesianFibrationCategory S
  have := Straightening.quasicategory_coCartesianFibrationCategory (S ⊗ Δ[1] : SSet.{u})
  -- the functor of the family
  let v : (coCartesianFibrationCategory S) _⦋0⦌ :=
    (CoherentNerve.ofNerve (coCartesianSubcategory S).Obj).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (⟨Over.mk p, hp⟩ : (coCartesianSubcategory S).Obj))
  obtain ⟨f, i₀, hi₀⟩ := (hE S).exists_invertible_edge v
  obtain ⟨F, rfl⟩ : ∃ F, SSet.unitHomEquiv _ (MonoidalClosed.curry' F) = f :=
    ⟨MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm f), by
      rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]⟩
  -- the functor over the product with the interval
  let j : SSet.uliftFunctor.{u + 1, u}.obj (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u + 1}) :=
    (LeftStraighten.Family.uliftStdSimplexIso ⦋1⦌).hom
  let G : SSet.uliftFunctor.{u + 1, u}.obj (S ⊗ Δ[1]) ⟶ CatInfty.{u} :=
    lift (SSet.uliftFunctor.{u + 1, u}.map (fst S Δ[1]) ≫ F)
      (SSet.uliftFunctor.{u + 1, u}.map (snd S Δ[1]) ≫ j) ≫ φ
  have hG₀ : SSet.uliftFunctor.{u + 1, u}.map (ι₀ : S ⟶ S ⊗ Δ[1]) ≫ G = F := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hφ d) (F.app d z))
    exact congrArg (φ.app d) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => rfl))
  have hG₁ : SSet.uliftFunctor.{u + 1, u}.map (ι₁ : S ⟶ S ⊗ Δ[1]) ≫ G = F ≫ ι₁ ≫ φ := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    exact congrArg (φ.app d) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => rfl))
  let w : (coCartesianFibrationCategory (S ⊗ Δ[1] : SSet.{u})) _⦋0⦌ :=
    (E _).app _ (SSet.unitHomEquiv _ (MonoidalClosed.curry' G))
  let r := coCartesianFibrationCategory.toOver w
  have hr : IsCoCartesianFibration r.hom :=
    (show (coCartesianSubcategory (S ⊗ Δ[1] : SSet.{u})).Obj from
      EnrichedFunctor.obj w ⟨⟨0⟩⟩).2
  obtain ⟨α, hα, hαe⟩ := hdata _ G w (Edge.id w) ⟨(Edge.InvStruct.invStructId w).ofEq rfl⟩
  -- the family is equivalent to the start
  obtain ⟨i₁, hi₁⟩ := exists_invertible_edge_of_natEquiv (hnat _ _ (ι₀ : S ⟶ S ⊗ Δ[1]))
    (diagramVertex G)
  obtain ⟨f₀, hf₀, hf₀'⟩ := Straightening.exists_fibrewise_equivalence i₀ hi₀
  have hsrc : ((MonoidalClosed.pre (SSet.uliftFunctor.{u + 1, u}.map
      (ι₀ : S ⟶ S ⊗ Δ[1]))).app CatInfty.{u} ≫ E S).app _ (diagramVertex G) =
      (E S).app _ (SSet.unitHomEquiv _ (MonoidalClosed.curry' F)) := by
    refine congrArg ((E S).app _) ?_
    exact (pre_app_diagramVertex _ _).trans (congrArg diagramVertex hG₀)
  obtain ⟨f₁, hf₁, hf₁'⟩ := Straightening.exists_fibrewise_equivalence
    (Edge.mk i₁.edge (i₁.src_eq.trans hsrc) i₁.tgt_eq) hi₁
  refine exists_family_of_restrictions hφ F hG₀ hG₁ (fun s => ?_) hr
    (isPullback_fibreProduct (ι₀ : S ⟶ S ⊗ Δ[1]) r) (isPullback_fibreProduct (ι₁ : S ⟶ S ⊗ Δ[1]) r)
    (g := f₀.left ≫ f₁.left) (Over.w (f₀ ≫ f₁)) (fun e he => hf₁ _ (hf₀ _ he)) (fun s => ?_)
    α hα hαe
  · exact congrArg (φ.app _) (Prod.ext (σ_naturality_apply F 0 (ULift.up s))
      (SSet.stdSimplex.ext _ _ fun i => rfl))
  · exact (fibreMap_comp f₀.left f₁.left (Over.w f₀) (Over.w f₁) s).symm ▸
      (hf₀' s).comp (hf₁' s)

end InfinityCat
