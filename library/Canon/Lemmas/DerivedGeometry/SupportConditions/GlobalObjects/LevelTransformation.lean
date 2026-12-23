import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelDescent
import Canon.Lemmas.InfinityCat.RelativeCylinderLift

/-!
# The transformation from the diagram of initial tuples

A point of `U` over each member of a nonempty finite set, naturally, makes a diagram of points of
`K` a section of the fibre powers, to which the section through initial tuples maps by a unique
transformation.  So the diagram of initial tuples maps to every such diagram.

## Main definitions and results

* `DerivedGeometry.tuplePower.members`, `DerivedGeometry.tuplePower.pointedSingleton`.
* `DerivedGeometry.tuplePower.exists_levelDiagram_transformation`, with the components: the
  images of edges out of the initial tuples.
* `DerivedGeometry.tuplePower.exists_transformation_of_section`: the transformation of a section.
* `DerivedGeometry.tuplePower.exists_members_lift`: the members from one of them.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends)

noncomputable section

namespace DerivedGeometry.tuplePower

/-- The members of a nonempty finite set. -/
def members : SmallIndex.{u} ⥤ Type :=
  AsSmall.down ⋙ ObjectProperty.ι _ ⋙ FintypeCat.incl

/-- The one-point set at its point, initial among the pointed sets. -/
def pointedSingleton : members.{u}.Elements :=
  ⟨singleton, PUnit.unit⟩

/-- It is initial. -/
def isInitialPointedSingleton : Limits.IsInitial pointedSingleton.{u} :=
  Limits.IsInitial.ofUniqueHom
    (fun x => ⟨AsSmall.up.map (ObjectProperty.homMk (FintypeCat.homMk fun _ : PUnit.{1} => x.2)),
      rfl⟩)
    fun x m => CategoryOfElements.ext _ _ _ (by
      apply ULift.down_injective
      ext ⟨⟩
      exact m.2)

section

variable {J : Type (u + 1)} [SmallCategory J] (F : J ⥤ Type) {m : ℕ}

/-- A chain with an element at its first object, as a chain of elements. -/
def elementChain (c : ComposableArrows J m) (t : F.obj (c.obj 0)) :
    ComposableArrows F.Elements m where
  obj i := ⟨c.obj i, F.map (c.map (homOfLE (Fin.zero_le i))) t⟩
  map {i j} g := ⟨c.map g, by
    rw [← Functor.map_comp_apply, ← c.map_comp, Subsingleton.elim (homOfLE (Fin.zero_le i) ≫ g)]⟩
  map_id _ := CategoryOfElements.ext _ _ _ (c.map_id _)
  map_comp _ _ := CategoryOfElements.ext _ _ _ (c.map_comp _ _)

/-- Maps of elements are equal when their maps of objects are. -/
theorem heq_of_val_heq {x x' y y' : F.Elements} (hx : x = x') (hy : y = y') (g : x ⟶ y)
    (g' : x' ⟶ y') (h : g.1 ≍ g'.1) : g ≍ g' := by
  subst hx hy
  exact heq_of_eq (CategoryOfElements.ext _ _ _ (eq_of_heq h))

/-- Restricting the chain of an element. -/
theorem whiskerLeft_elementChain (c : ComposableArrows J m) (t : F.obj (c.obj 0)) {l : ℕ}
    (θ : Fin (l + 1) →o Fin (m + 1)) :
    (elementChain F c t).whiskerLeft θ.monotone.functor =
      elementChain F (c.whiskerLeft θ.monotone.functor)
        (F.map (c.map (homOfLE (Fin.zero_le (θ 0)))) t) := by
  have hobj : ∀ i, ((elementChain F c t).whiskerLeft θ.monotone.functor).obj i =
      (elementChain F (c.whiskerLeft θ.monotone.functor)
        (F.map (c.map (homOfLE (Fin.zero_le (θ 0)))) t)).obj i := fun i => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact (congrArg (fun h => F.map h t) ((congrArg c.map (Subsingleton.elim _ _)).trans
      (c.map_comp _ _))).trans (Functor.map_comp_apply F _ _ t)
  exact CategoryTheory.Functor.hext hobj fun i j g =>
    heq_of_val_heq F (hobj i) (hobj j) _ _ HEq.rfl

end

variable {U K : SSet.{u + 1}} {f : U ⟶ K}

/-- The sub-chain along an operator. -/
private abbrev sub {n : SimplexCategoryᵒᵖ} (c : (nerve SmallIndex.{u}).obj n) {k : SimplexCategory}
    (θ : k ⟶ n.unop) : ComposableArrows SmallIndex.{u} k.len :=
  ComposableArrows.whiskerLeft (c : ComposableArrows SmallIndex.{u} n.unop.len)
    θ.toOrderHom.monotone.functor

/-- The tuple of the members at an object. -/
def membersTuple (y : nerve SmallIndex.{u} ⟶ K) (σ : nerve members.{u}.Elements ⟶ U)
    (hσ : σ ≫ f = nerveMap (CategoryOfElements.π members.{u}) ≫ y) (T : SmallIndex.{u}) :
    ((powers f).obj (op T)) _⦋0⦌ :=
  ⟨(y.app (op ⦋0⦌) (nerveEquiv.symm T),
      fun t => σ.app (op ⦋0⦌) (nerveEquiv.symm (members.{u}.elementsMk T t))),
    fun t => (ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋0⦌))
      (nerveEquiv.symm (members.{u}.elementsMk T t))).trans
      (congrArg (y.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))⟩

/-- **A diagram with natural members is a section of the fibre powers.** -/
theorem exists_section_of_members (y : nerve SmallIndex.{u} ⟶ K)
    (σ : nerve members.{u}.Elements ⟶ U)
    (hσ : σ ≫ f = nerveMap (CategoryOfElements.π members.{u}) ≫ y) :
    ∃ ψ : nerve SmallIndex.{u} ⟶ relativeContravariantNerve (powers f),
      ψ ≫ relativeContravariantNerve.proj _ = 𝟙 _ ∧
      ψ ≫ relativeContravariantNerve.desc (powersImage f) = y ∧
      ∀ T, ψ.app (op ⦋0⦌) (nerveEquiv.symm T) =
        (relativeContravariantNerve.inclusion (powers f) T).app _ (membersTuple y σ hσ T) := by
  refine ⟨{ app := fun n => ↾fun c =>
      { chain := c
        family := fun k θ =>
          ⟨(y.app (op k) (sub c θ), fun t => σ.app (op k) (elementChain members (sub c θ) t)),
            fun t => ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op k)) _⟩
        compat := fun k l ψ θ => by
          refine tuplePower.ext f ?_ fun t => ?_
          · have hsub : sub c (ψ ≫ θ) =
                (nerve SmallIndex.{u}).map ψ.op (sub c θ : (nerve SmallIndex.{u}).obj (op k)) :=
              rfl
            exact (congrArg (y.app (op l)) hsub).trans (NatTrans.naturality_apply y ψ.op _)
          · exact (congrArg (σ.app (op l))
              (whiskerLeft_elementChain members.{u} (sub c θ) t ψ.toOrderHom).symm).trans
              (NatTrans.naturality_apply σ ψ.op (elementChain members.{u} (sub c θ) t :
                (nerve members.{u}.Elements).obj (op k))) }
            naturality := fun _ _ _ => rfl }, rfl, rfl, fun T => ?_⟩
  refine relativeContravariantNerve.simplex_ext rfl fun k θ => ?_
  refine eq_of_heq ((relativeContravariantNerve.map_eqToHom_heq (powers f) rfl _).trans
    (heq_of_eq (tuplePower.ext f ?_ fun t => ?_)))
  · exact NatTrans.naturality_apply y θ.op (nerveEquiv.symm T : (nerve SmallIndex.{u}).obj (op ⦋0⦌))
  · refine Eq.trans (congrArg (σ.app (op k)) ?_)
      (NatTrans.naturality_apply σ θ.op (nerveEquiv.symm (members.{u}.elementsMk T t) :
        (nerve members.{u}.Elements).obj (op ⦋0⦌)))
    refine CategoryTheory.Functor.hext (fun i => Sigma.ext rfl (heq_of_eq ?_)) fun i j g => ?_
    · exact ConcreteCategory.congr_hom (members.{u}.map_id T) t
    · exact heq_of_val_heq members.{u} (Sigma.ext rfl (heq_of_eq
        (ConcreteCategory.congr_hom (members.{u}.map_id T) t))) (Sigma.ext rfl (heq_of_eq
        (ConcreteCategory.congr_hom (members.{u}.map_id T) t))) _ _ HEq.rfl

/-- A simplex over a constant chain is included from the value at its object. -/
theorem exists_eq_inclusion {n : SimplexCategory}
    (s : ContravariantNerveSimplex (powers f) n) (T : SmallIndex.{u})
    (hs : s.chain = (Functor.const _).obj T) :
    ∃ x : ((powers f).obj (op T)).obj (op n),
      s = (relativeContravariantNerve.inclusion (powers f) T).app (op n) x := by
  obtain ⟨chain, family, compat⟩ := s
  subst hs
  refine ⟨family n (𝟙 n), relativeContravariantNerve.simplex_ext rfl fun k θ => ?_⟩
  refine eq_of_heq ((relativeContravariantNerve.map_eqToHom_heq (powers f) rfl _).trans
    (heq_of_eq (Eq.trans ?_ (relativeContravariantNerve.compat_id
      ⟨(Functor.const _).obj T, family, compat⟩ θ))))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((powers f).map_id (op T)) (op k)) _).symm

/-- The component of a vertical homotopy of sections is an edge of the value. -/
theorem exists_edge_of_proj_eq_fst
    (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ relativeContravariantNerve (powers f))
    (hH : H ≫ relativeContravariantNerve.proj _ = fst _ _) (T : SmallIndex.{u})
    (x y : ((powers f).obj (op T)) _⦋0⦌)
    (h₀ : (ι₀ ≫ H).app (op ⦋0⦌) (nerveEquiv.symm T) =
      (relativeContravariantNerve.inclusion (powers f) T).app _ x)
    (h₁ : (ι₁ ≫ H).app (op ⦋0⦌) (nerveEquiv.symm T) =
      (relativeContravariantNerve.inclusion (powers f) T).app _ y) :
    ∃ e : Edge x y, SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm T)) (𝟙 Δ[1]) ≫ H) =
      (relativeContravariantNerve.inclusion (powers f) T).app _ e.edge := by
  let g := lift (SSet.const (nerveEquiv.symm T)) (𝟙 Δ[1]) ≫ H
  obtain ⟨e, he⟩ := exists_eq_inclusion (SSet.yonedaEquiv g) T (by
    change (relativeContravariantNerve.proj (powers f)).app (op ⦋1⦌) (SSet.yonedaEquiv g) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, lift_fst]
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl)
  have hinj : ∀ a b : ((powers f).obj (op T)) _⦋0⦌,
      (relativeContravariantNerve.inclusion (powers f) T).app _ a =
        (relativeContravariantNerve.inclusion (powers f) T).app _ b → a = b := by
    intro a b h
    obtain ⟨-, h⟩ := ContravariantNerveSimplex.mk.inj h
    have h' := congrFun (congrFun (eq_of_heq h) ⦋0⦌) (𝟙 _)
    exact (Functor.map_id_apply ((powers f).obj (op T)) (op ⦋0⦌) a).symm.trans
      (h'.trans (Functor.map_id_apply ((powers f).obj (op T)) (op ⦋0⦌) b))
  have hδ : ∀ i : Fin 2, (relativeContravariantNerve.inclusion (powers f) T).app _
      (((powers f).obj (op T)).δ i.rev e) =
        (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H).app (op ⦋0⦌)
          (nerveEquiv.symm T) := fun i => by
    rw [SSet.δ_naturality_apply]
    refine (congrArg _ he).symm.trans ?_
    refine (SSet.δ_naturality_apply g i.rev _).symm.trans (congrArg (H.app (op ⦋0⦌)) ?_)
    refine Prod.ext ?_ ?_
    · exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      fin_cases i <;> fin_cases l <;> rfl
  exact ⟨Edge.mk e (hinj _ _ ((hδ 0).trans h₀)) (hinj _ _ ((hδ 1).trans h₁)), he⟩

/-- Initial tuples over all finite sets are the values of a section of the powers. -/
theorem exists_powersSection (c : ∀ T : Index, ((tuplePower f).obj (op T.1)) _⦋0⦌)
    (hc : ∀ T, IsStronglyInitial (c T)) :
    ∃ φ : nerve SmallIndex.{u} ⟶ relativeContravariantNerve (powers f),
      φ ≫ relativeContravariantNerve.proj _ = 𝟙 _ ∧
      ∀ T, φ.app (op ⦋0⦌) (nerveEquiv.symm T) =
        (relativeContravariantNerve.inclusion (powers f) T).app _ (c (AsSmall.down.obj T)) := by
  let x : ∀ T : SmallIndex.{u}, ((powers f).obj (op T)) _⦋0⦌ := fun T => c (AsSmall.down.obj T)
  obtain ⟨φ, hφ, hφm⟩ := IsInitialOver.exists_section
    (π := relativeContravariantNerve.proj (powers f))
    (fun a =>
      (relativeContravariantNerve.inclusion (powers f) (nerveEquiv a)).app _ (x (nerveEquiv a)))
    (fun a => nerveEquiv.injective rfl) fun a =>
      relativeContravariantNerve.isInitialOver_proj _ fun {j} h => by
        obtain rfl : nerveEquiv a = j := h
        rw [relativeContravariantNerve.firstValue_inclusion _ _ rfl, eqToHom_refl, op_id,
          (powers f).map_id]
        exact hc _
  exact ⟨φ, hφ, fun T => hφm (nerveEquiv.symm T)⟩

/-- **A section through initial tuples maps to every diagram with natural members.** -/
theorem exists_transformation_of_section (c : ∀ T : Index, ((tuplePower f).obj (op T.1)) _⦋0⦌)
    (hc : ∀ T, IsStronglyInitial (c T))
    {φ : nerve SmallIndex.{u} ⟶ relativeContravariantNerve (powers f)}
    (hφp : φ ≫ relativeContravariantNerve.proj _ = 𝟙 _)
    (hφ : ∀ T, φ.app (op ⦋0⦌) (nerveEquiv.symm T) =
      (relativeContravariantNerve.inclusion (powers f) T).app _ (c (AsSmall.down.obj T)))
    (y : nerve SmallIndex.{u} ⟶ K) (σ : nerve members.{u}.Elements ⟶ U)
    (hσ : σ ≫ f = nerveMap (CategoryOfElements.π members.{u}) ≫ y) :
    ∃ H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ K,
      ι₀ ≫ H = φ ≫ relativeContravariantNerve.desc (powersImage f) ∧ ι₁ ≫ H = y ∧
        ∀ T : SmallIndex.{u}, ∃ e : Edge (X := (powers f).obj (op T))
            (c (AsSmall.down.obj T) : ((powers f).obj (op T)) _⦋0⦌) (membersTuple y σ hσ T),
          ((powersImage f).app (op T)).app (op ⦋1⦌) e.edge =
            SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm T)) (𝟙 Δ[1]) ≫ H) := by
  let r := relativeContravariantNerve.desc (powersImage f)
  obtain ⟨ψ, hψp, hψ, hψv⟩ := exists_section_of_members y σ hσ
  obtain ⟨H, -, h₀, h₁, hH⟩ := IsInitialOver.exists_cylinder_lift
    (π := relativeContravariantNerve.proj (powers f)) (⊥ : (nerve SmallIndex.{u}).Subcomplex)
    ((⊥ : (nerve SmallIndex.{u}).Subcomplex).ι ▷ _ ≫ fst _ _ ≫ φ) (g₀ := φ) (g₁ := ψ)
    (by ext d ⟨x, hx⟩; exact hx.elim) (by ext d ⟨x, hx⟩; exact hx.elim) (fst _ _)
    (by ext d ⟨⟨x, hx⟩, _⟩; exact hx.elim) (by rw [hφp, ι₀_fst]) (by rw [hψp, ι₁_fst])
    fun n d _ => by
      obtain ⟨T, hT⟩ := nerveEquiv.symm.surjective
        ((nerve SmallIndex.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op d)
      rw [← hT, hφ]
      exact relativeContravariantNerve.isInitialOver_proj _ fun {j} h => by
        obtain rfl : T = j := h
        refine (congrArg IsStronglyInitial
          (relativeContravariantNerve.firstValue_inclusion (P := powers f) T _ rfl)).mpr ?_
        rw [eqToHom_refl, op_id, (powers f).map_id]
        exact hc _
  refine ⟨H ≫ r, by rw [reassoc_of% h₀], by rw [reassoc_of% h₁, hψ], fun T => ?_⟩
  obtain ⟨e, he⟩ := exists_edge_of_proj_eq_fst H hH T _ _
    ((congrArg (fun g => g.app (op ⦋0⦌) (nerveEquiv.symm T)) h₀).trans (hφ T))
    ((congrArg (fun g => g.app (op ⦋0⦌) (nerveEquiv.symm T)) h₁).trans (hψv T))
  refine ⟨e, ?_⟩
  rw [← Category.assoc, SSet.yonedaEquiv_comp, he]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (relativeContravariantNerve.inclusion_desc (powersImage f) T) (op ⦋1⦌)) _).symm

variable {X S : SSet.{u + 1}} {q : X ⟶ S} [Quasicategory S]

/-- **The diagram of initial tuples, with its transformations.**  Sections descend along it when
they descend to the image, and it maps to every diagram with natural members. -/
theorem exists_levelDiagram_transformation [Quasicategory K] (hq : IsCoCartesianFibration q)
    (v : K ⟶ S) (hf : leftFibrations f) (c : ∀ T : Index, ((tuplePower f).obj (op T.1)) _⦋0⦌)
    (hc : ∀ T, IsStronglyInitial (c T))
    (hW : Descends q v (InfinityCat.fullSubcomplex K (imageVertices f)).ι) :
    ∃ L : nerve SmallIndex.{u} ⟶ K,
      (∀ T : SmallIndex.{u}, L.app (op ⦋0⦌) (nerveEquiv.symm T) =
        ((image f).app (op (AsSmall.down.obj T).1)).app _ (c (AsSmall.down.obj T))) ∧
      Descends q v L ∧
      ∀ (y : nerve SmallIndex.{u} ⟶ K) (σ : nerve members.{u}.Elements ⟶ U)
        (hσ : σ ≫ f = nerveMap (CategoryOfElements.π members.{u}) ≫ y),
          ∃ H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ K, ι₀ ≫ H = L ∧ ι₁ ≫ H = y ∧
            ∀ T : SmallIndex.{u}, ∃ e : Edge (X := (powers f).obj (op T))
                (c (AsSmall.down.obj T) : ((powers f).obj (op T)) _⦋0⦌) (membersTuple y σ hσ T),
              ((powersImage f).app (op T)).app (op ⦋1⦌) e.edge =
                SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm T)) (𝟙 Δ[1]) ≫ H) := by
  let r := relativeContravariantNerve.desc (powersImage f)
  obtain ⟨φ, hφp, hφ, -, hdφ⟩ := relativeContravariantNerve.exists_section_descends
    (P := powers f) hq (r ≫ v) (fun T => c (AsSmall.down.obj T)) fun T => hc _
  refine ⟨φ ≫ r, fun T => ?_, (hW.comp (descends_lift_powers hq hf hasPointShift_id _)).comp hdφ,
    exists_transformation_of_section c hc hφp hφ⟩
  refine (NatTrans.comp_app_apply φ r _ _).trans ((congrArg (r.app _) (hφ T)).trans ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (relativeContravariantNerve.inclusion_desc (powersImage f) T) (op ⦋0⦌)) _

/-- **One member over the one-point set gives natural members.** -/
theorem exists_members_lift (hf : leftFibrations f) (y : nerve SmallIndex.{u} ⟶ K) (u₀ : U _⦋0⦌)
    (hu : f.app _ u₀ = y.app (op ⦋0⦌) (nerveEquiv.symm singleton.{u})) :
    ∃ σ : nerve members.{u}.Elements ⟶ U,
      σ ≫ f = nerveMap (CategoryOfElements.π members.{u}) ≫ y ∧
        σ.app (op ⦋0⦌) (nerveEquiv.symm pointedSingleton.{u}) = u₀ := by
  let z : (nerve members.{u}.Elements) _⦋0⦌ := nerveEquiv.symm pointedSingleton.{u}
  have sq : CommSq (SSet.yonedaEquiv.symm u₀) (SSet.yonedaEquiv.symm z) f
      (nerveMap (CategoryOfElements.π members.{u}) ≫ y) :=
    ⟨by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm
        (hu.trans (congrArg (y.app _) (ComposableArrows.ext₀ rfl)))⟩
  have hz : IsStronglyInitial z := fun n σ hσ =>
    nerve_boundary_extension_of_isInitial isInitialPointedSingleton.{u} n σ hσ
  have := hz.leftAnodyne f hf
  refine ⟨sq.lift, sq.fac_right, SSet.yonedaEquiv.symm.injective ?_⟩
  exact (SSet.yonedaEquiv_symm_comp z sq.lift).symm.trans sq.fac_left

end DerivedGeometry.tuplePower
