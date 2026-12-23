import Canon.AlgebraicTopology.Quasicategory.Presentable.EnCenter
import Canon.AlgebraicTopology.Quasicategory.Presentable.EnCenter.Operad.Sanity
import Canon.Lemmas.InfinityCat.CoherentDiscrete

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace EnCenterSanity

open FinDoublyBased

/-- The pointed set `⟨n⟩` with the second base point `p`, if this is given. -/
abbrev based (n : ℕ) (p : Option (Fin n)) : FinDoublyBased :=
  ⟨n, p⟩

/-- There is no morphism `⟨1⟩ → (∅ ⊔ +)_∗` in `Fin₊`: `+` must lie in the preimage of `+`. -/
theorem isEmpty_hom_to_plus : IsEmpty (Hom (based 1 none) (based 1 (some 0))) :=
  ⟨fun f => by
    obtain ⟨p, hp, -⟩ := f.plus_mem 0 rfl
    cases hp⟩

/-- The only morphism `(∅ ⊔ +)_∗ → ⟨1⟩` in `Fin₊` sends `+` to `∗`. -/
theorem hom_from_plus (f : Hom (based 1 (some 0)) (based 1 none)) (x : Option (Fin 1)) :
    f.toHom.hom.toFun x = none := by
  rcases x with _ | i
  · exact f.toHom.hom.map_point
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    exact (f.map_plus 0 rfl).elim id id

/-- The morphism `(∅ ⊔ +)_∗ → ⟨1⟩` in `Fin₊` exists. -/
theorem nonempty_hom_from_plus : Nonempty (based 1 (some 0) ⟶ based 1 none) :=
  ⟨⟨FinPointed.ofPartial fun _ => none, fun _ _ => Or.inl rfl, fun _ hq => by cases hq⟩⟩

/-- Every based map `⟨m⟩ → ⟨n⟩` is a morphism `I_∗ → J_∗` of `Fin₊`: `Fin∗ ⊆ Fin₊` is full. -/
theorem exists_hom_of_based (m n : ℕ)
    (f : forget.obj (based m none) ⟶ forget.obj (based n none)) :
    ∃ g : based m none ⟶ based n none, forget.map g = f :=
  ⟨Hom.mk (X := based m none) (Y := based n none) f (fun _ hp => (Option.not_mem_none _ hp).elim)
    (fun _ hq => (Option.not_mem_none _ hq).elim), rfl⟩

/-- The functor `Fin₊ → Fin∗` forgetting `+` is faithful. -/
theorem forget_faithful : FinDoublyBased.forget.Faithful :=
  ⟨fun {_ _} _ _ h => Hom.ext h⟩

/-- Along the identity of `N(Fin∗)`, the fibre product `F₊` is `N(Fin₊)`. -/
theorem fiberProduct_id :
    Nonempty (FinDoublyBased.fiberProduct (𝟙 (nerve FinPointed)) ≅ nerve FinDoublyBased) := by
  unfold FinDoublyBased.fiberProduct
  have hc := (pullback.condition (f := 𝟙 (nerve FinPointed))
    (g := nerveMap FinDoublyBased.forget)).symm
  rw [Category.comp_id] at hc
  exact ⟨{ hom := pullback.snd _ _
           inv := pullback.lift (nerveMap FinDoublyBased.forget) (𝟙 _)
             (by rw [Category.comp_id, Category.id_comp])
           hom_inv_id := by
             apply pullback.hom_ext
             · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
               exact hc
             · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
           inv_hom_id := pullback.lift_snd _ _ _ }⟩

/-- The operators of the commutative operad form a discrete space. -/
theorem discreteTopology_operators_comm (m n : ℕ) : DiscreteTopology (comm.Operators m n) := by
  have (S : Type) [Finite S] : DiscreteTopology (comm.ops S) :=
    inferInstanceAs (DiscreteTopology PUnit)
  infer_instance

/-- For the commutative operad the ∞-category is the nerve of the category of finite pointed
sets. -/
theorem isIso_toNerveFinPointed_comm : IsIso comm.toNerveFinPointed := by
  have h (d) : IsIso ((CoherentNerve.ofNerve comm.OperatorCategory).app d) :=
    (isIso_iff_bijective _).2 <|
      CoherentNerve.ofNerve_app_bijective_of_discrete comm.OperatorCategory (fun m n d s => by
        have : DiscreteTopology (TopCat.of (m ⟶ n)) := discreteTopology_operators_comm m n
        obtain ⟨f, hf⟩ := TopCat.toSSet_simplex_eq_const (TopCat.of (m ⟶ n)) d s
        refine ⟨f, hf.trans ?_⟩
        rw [CoherentNerve.constSimplex, TopCat.OperadData.OperatorCategory.homEquiv'_eq]
        rfl) d
  have := NatIso.isIso_of_isIso_app (CoherentNerve.ofNerve comm.OperatorCategory)
  have e : CoherentNerve.ofNerve comm.OperatorCategory ≫ comm.toNerveFinPointed =
      nerveMap (TopCat.OperadData.OperatorCategory.forget comm) := by
    ext d x
    exact CoherentNerve.toNerveApp_ofOrderFunctor _ _ x
  let L : FinPointed ⥤ comm.OperatorCategory :=
    { obj := id, map := fun f => ⟨f, fun _ => PUnit.unit⟩ }
  have : IsIso (nerveMap (TopCat.OperadData.OperatorCategory.forget comm)) := ⟨nerveMap L, rfl, rfl⟩
  have : IsIso (CoherentNerve.ofNerve comm.OperatorCategory ≫ comm.toNerveFinPointed) := by rwa [e]
  exact IsIso.of_isIso_comp_left (CoherentNerve.ofNerve comm.OperatorCategory) _

/-- For the commutative operad `F₊` is the nerve of `Fin₊`. -/
theorem nonempty_plus_comm_iso : Nonempty (comm.plus ≅ nerve FinDoublyBased) :=
  have := isIso_toNerveFinPointed_comm
  let e := asIso (pullback.snd comm.toNerveFinPointed (nerveMap FinDoublyBased.forget))
  ⟨e⟩

/-- The vertex `i` of the nerve of `Fin k`. -/
abbrev vtx {k : ℕ} (i : Fin k) : (nerve (Fin k)) _⦋0⦌ := nerveEquiv.symm i

/-- In the poset `0 < 1 < 2` pointed at `1`, the object `2` has an object `1 → 2`. -/
theorem nonempty_objectOf : Nonempty (SSet.ObjectOf (vtx (1 : Fin 3)) (vtx 2)) :=
  ⟨nerve.edgeMk (homOfLE (by decide : (1 : Fin 3) ≤ 2))⟩

/-- In the poset `0 < 1 < 2` pointed at `1`, the object `2` has no functional `2 → 1`. -/
theorem isEmpty_functional : IsEmpty (SSet.Functional (vtx (1 : Fin 3)) (vtx 2)) :=
  ⟨fun e => absurd (leOfHom (nerve.homEquiv e)) (by decide)⟩

/-- In the poset `0 < 1 < 2` pointed at `1`, the object `0` has no object `1 → 0`. -/
theorem isEmpty_objectOf : IsEmpty (SSet.ObjectOf (vtx (1 : Fin 3)) (vtx 0)) :=
  ⟨fun e => absurd (leOfHom (nerve.homEquiv e)) (by decide)⟩

/-- In the poset `0 < 1 < 2` pointed at `1`, the object `0` has a functional `0 → 1`. -/
theorem nonempty_functional : Nonempty (SSet.Functional (vtx (1 : Fin 3)) (vtx 0)) :=
  ⟨nerve.edgeMk (homOfLE (by decide : (0 : Fin 3) ≤ 1))⟩

end EnCenterSanity
