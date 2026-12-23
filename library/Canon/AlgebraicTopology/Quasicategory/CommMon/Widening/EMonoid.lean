import Canon.AlgebraicTopology.Quasicategory.CommMon
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial SSet SimplicialCategory

noncomputable section

namespace EMonoidWidening

section Legs

variable {K A Q Q' Y : SSet.{u}}

/-- Evaluation `K ⊗ Q^K ⟶ Q` is natural in `Q`, on vertices.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem ev_map (h : Q ⟶ Q') (k : K _⦋0⦌) (y : ((ihom K).obj Q) _⦋0⦌) :
    ((ihom.ev K).app Q').app _ ((k, ((ihom K).map h).app _ y) : (K ⊗ (ihom K).obj Q') _⦋0⦌) =
      h.app _ (((ihom.ev K).app Q).app _ ((k, y) : (K ⊗ (ihom K).obj Q) _⦋0⦌)) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (ihom.ev_naturality K h) _)
    ((k, y) : (K ⊗ (ihom K).obj Q) _⦋0⦌)

/-- Evaluation of a curried map at a vertex, on vertices.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem ev_curry (f : K ⊗ A ⟶ Q) (k : K _⦋0⦌) (a : A _⦋0⦌) :
    ((ihom.ev K).app Q).app _ ((k, (curry f).app _ a) : (K ⊗ (ihom K).obj Q) _⦋0⦌) =
      f.app _ ((k, a) : (K ⊗ A) _⦋0⦌) := by
  have h := uncurry_curry f
  rw [uncurry_eq] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) ((k, a) : (K ⊗ A) _⦋0⦌)

/-- The vertex of `Δ[0]`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- A vertex of `sHom Δ[1] Y`, transposed to a map `Δ[1] ⊗ Δ[0] ⟶ Y`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
def transpose (z : (sHom Δ[1] Y) _⦋0⦌) : Δ[1] ⊗ Δ[0] ⟶ Y :=
  ((Functor.functorHomEquiv Δ[1] Y Δ[0]).trans (Functor.homObjEquiv Δ[1] Y Δ[0]))
    (yonedaEquiv.symm z)

/-- Restriction to the vertex `i` of `Δ[1]`, read through the transposition.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem transpose_evVertex (i : Fin 2) (z : (sHom Δ[1] Y) _⦋0⦌) :
    (((Functor.functorHomEquiv Δ[0] Y Δ[0]).trans (Functor.homObjEquiv Δ[0] Y Δ[0]))
      (yonedaEquiv.symm ((Y.evVertex i).app _ z))).app _ ((pt, pt) : (Δ[0] ⊗ Δ[0] : SSet) _⦋0⦌) =
    (transpose z).app _ ((stdSimplex.obj₀Equiv.symm i, pt) : (Δ[1] ⊗ Δ[0] : SSet) _⦋0⦌) := rfl

/-- `Y ⟶ sHom Δ[0] Y` read back at the vertex is the identity.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem transpose_toE (x : Y _⦋0⦌) :
    (((Functor.functorHomEquiv Δ[0] Y Δ[0]).trans (Functor.homObjEquiv Δ[0] Y Δ[0]))
      (yonedaEquiv.symm (Y.toEHomStdSimplexZero.app _ x))).app _
        ((pt, pt) : (Δ[0] ⊗ Δ[0] : SSet) _⦋0⦌) = x := by
  obtain ⟨g, hg⟩ : ∃ g : op ⦋0⦌ ⟶ op ⦋0⦌,
      (((Functor.functorHomEquiv Δ[0] Y Δ[0]).trans (Functor.homObjEquiv Δ[0] Y Δ[0]))
      (yonedaEquiv.symm (Y.toEHomStdSimplexZero.app _ x))).app _
        ((pt, pt) : (Δ[0] ⊗ Δ[0] : SSet) _⦋0⦌) = Y.map g x := ⟨_, rfl⟩
  rw [hg, show g = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _), Functor.map_id_apply]

/-- The edge of `Y` carried by a vertex of `sHom Δ[1] Y`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
def edgeOf (z : (sHom Δ[1] Y) _⦋0⦌) : Y _⦋1⦌ :=
  (transpose z).app _ ((yonedaEquiv (𝟙 Δ[1]), (Δ[0] : SSet.{u}).map
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op pt) : (Δ[1] ⊗ Δ[0] : SSet) _⦋1⦌)

/-- The faces of `edgeOf z` are the values of `z` at the two vertices.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem edgeOf_δ (z : (sHom Δ[1] Y) _⦋0⦌) (i : Fin 2) :
    Y.δ i (edgeOf z) =
      (transpose z).app _
        ((stdSimplex.obj₀Equiv.symm (1 - i), pt) : (Δ[1] ⊗ Δ[0] : SSet) _⦋0⦌) := by
  have h := δ_naturality_apply (transpose z) i ((yonedaEquiv (𝟙 Δ[1]), (Δ[0] : SSet.{u}).map
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op pt) : (Δ[1] ⊗ Δ[0] : SSet) _⦋1⦌)
  rw [edgeOf, ← h]
  congr 1
  refine Prod.ext (stdSimplex.obj₀Equiv.injective ?_)
    (stdSimplex.obj₀Equiv.injective ((Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm))
  rw [Equiv.apply_symm_apply]
  fin_cases i <;> rfl

/-- A constant map takes its value on vertices.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem const_app_zero {X : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y := by
  change Y.map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op y = y
  rw [show (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ from
    SimplexCategory.isTerminalZero.hom_ext _ _, op_id, Functor.map_id_apply]

/-- The diagram vertex of `g : K ⟶ Q`, evaluated at `k`, is `g k`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem ev_diagramVertex (g : K ⟶ Q) (k : K _⦋0⦌) :
    ((ihom.ev K).app Q).app _ ((k, diagramVertex g) : (K ⊗ (ihom K).obj Q) _⦋0⦌) =
      g.app _ k := by
  rw [diagramVertex, ← Category.id_comp (curry (fst K Δ[0] ≫ g)), yonedaEquiv_comp, ev_curry]
  rfl

/-- A cocone under `p : K ⟶ Y` (a vertex of the fat slice) has, for every vertex `k` of `K`, a leg:
an edge of `Y` from `p k` to the apex.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem exists_leg (p : K ⟶ Y) (c : (coconeSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    ∃ e : Y _⦋1⦌, Y.δ 1 e = p.app _ k ∧ Y.δ 0 e = coconeApex c := by
  have hw := pullback.condition
    (f := lift ((ihom K).map (Y.evVertex 0)) ((ihom K).map (Y.evVertex 1)))
    (g := lift (const (diagramVertex (p ≫ Y.toEHomStdSimplexZero)))
      (curry (snd K Y ≫ Y.toEHomStdSimplexZero)))
  have e0 := hw =≫ fst _ _
  have e1 := hw =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at e0 e1
  have h0 : ((ihom K).map (Y.evVertex 0)).app _ (coconeLegs c) =
      diagramVertex (p ≫ Y.toEHomStdSimplexZero) := by
    have h0' := ConcreteCategory.congr_hom (NatTrans.congr_app e0 (op ⦋0⦌)) c
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, const_app_zero] at h0'
    exact h0'
  have h1 : ((ihom K).map (Y.evVertex 1)).app _ (coconeLegs c) =
      (curry (snd K Y ≫ Y.toEHomStdSimplexZero)).app _ (coconeApex c) := by
    have h1' := ConcreteCategory.congr_hom (NatTrans.congr_app e1 (op ⦋0⦌)) c
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply] at h1'
    exact h1'
  let z := ((ihom.ev K).app _).app _ ((k, coconeLegs c) : (K ⊗ (ihom K).obj (sHom Δ[1] Y)) _⦋0⦌)
  refine ⟨edgeOf z, ?_, ?_⟩
  · refine (edgeOf_δ z 1).trans ((transpose_evVertex 0 z).symm.trans ?_)
    rw [← ev_map, h0, ev_diagramVertex]
    exact transpose_toE _
  · refine (edgeOf_δ z 0).trans ((transpose_evVertex 1 z).symm.trans ?_)
    rw [← ev_map, h1, ev_curry]
    exact transpose_toE _

/-- An edge `a → b` of `X.op` is an edge `b → a` of `X`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem exists_edge_of_op {X : SSet.{u}} {a b : X.op _⦋0⦌} {e : X.op _⦋1⦌}
    (h1 : X.op.δ 1 e = a) (h0 : X.op.δ 0 e = b) :
    ∃ e' : X _⦋1⦌, X.δ 1 e' = opObjEquiv b ∧ X.δ 0 e' = opObjEquiv a := by
  refine ⟨opObjEquiv e, ?_, ?_⟩
  · rw [← h0, op_δ, Equiv.apply_symm_apply]
    rfl
  · rw [← h1, op_δ, Equiv.apply_symm_apply]
    rfl

end Legs

/-- The poset of the nonzero maps `Fin 2 → Bool`, pointwise ordered: `10`, `01` below `11`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
abbrev P : Type := {x : Fin 2 → Bool // x ≠ ⊥}

/-- The top `11` of `P`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
def topP : P := ⟨⊤, by decide⟩

/-- The point `10` of `P`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
def leftP : P := ⟨![true, false], by decide⟩

/-- The point `01` of `P`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
def rightP : P := ⟨![false, true], by decide⟩

/-- `11` is the top of `P`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem le_topP (x : P) : x ≤ topP := fun _ => le_top

/-- `10` and `01` have no lower bound in `P`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem no_lower_bound (z : P) (h₁ : z ≤ leftP) (h₂ : z ≤ rightP) : False := by
  obtain ⟨x, hx⟩ := z
  apply hx
  funext i
  fin_cases i
  · exact le_bot_iff.1 (h₂ 0)
  · exact le_bot_iff.1 (h₁ 1)

/-- An edge of `N(P)` from `x` to `y` gives `x ≤ y`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem le_of_edge {x y : (nerve P) _⦋0⦌} (e : (nerve P) _⦋1⦌) (h1 : (nerve P).δ 1 e = x)
    (h0 : (nerve P).δ 0 e = y) : nerveEquiv x ≤ nerveEquiv y :=
  leOfHom (nerve.homEquiv (Edge.mk e h1 h0))

/-- The two-point diagram `10, 01` of `N(P)`, as a subcomplex of `N(P).op`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
abbrev pairShape : (nerve P).op.Subcomplex :=
  ⨆ i : Fin 2, Subcomplex.range (yonedaEquiv.symm
    (opObjEquiv.symm (nerveEquiv.symm (![leftP, rightP] i))) : Δ[0] ⟶ (nerve P).op)

/-- The two-point diagram is finite.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
instance : SSet.Finite (pairShape : SSet) := (finite_iSup_iff _).2 fun _ => inferInstance

/-- The two-point diagram has dimension `< 1`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
instance : (pairShape : SSet).HasDimensionLT 1 :=
  (hasDimensionLT_iSup_iff _ 1).2 fun _ => inferInstance

/-- The dropped hypothesis fails at the instance, (2): `N(P)` does not admit finite products
(`SSet.HasFiniteProducts`): a cocone in `N(P).op` under the two-point diagram `10, 01` would give
a lower bound of `10` and `01` in `P`.
See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem not_hasFiniteProducts : ¬ HasFiniteProducts (nerve P) := by
  intro h
  obtain ⟨c, -⟩ := h (pairShape : SSet) pairShape.ι
  have leg (i : Fin 2) : nerveEquiv (opObjEquiv (coconeApex c)) ≤ ![leftP, rightP] i := by
    have hle := le_iSup (fun j : Fin 2 => Subcomplex.range (yonedaEquiv.symm
      (opObjEquiv.symm (nerveEquiv.symm (![leftP, rightP] j))) : Δ[0] ⟶ (nerve P).op)) i
    have hk : opObjEquiv.symm (nerveEquiv.symm (![leftP, rightP] i)) ∈
        (pairShape.obj (op ⦋0⦌)) :=
      hle _ ⟨yonedaEquiv (𝟙 _), by rw [← yonedaEquiv_comp, Category.id_comp,
        Equiv.apply_symm_apply]⟩
    obtain ⟨e, h1, h0⟩ := exists_leg pairShape.ι c ⟨_, hk⟩
    obtain ⟨e', h1', h0'⟩ := exists_edge_of_op h1 h0
    have := le_of_edge e' h1' h0'
    exact this
  exact no_lower_bound _ (leg 0) (leg 1)

section Exp

variable (K : SSet.{u})

/-- `h(K ⊗ A) ≅ hK × hA`, natural in `A` (`hoFunctor` is cartesian monoidal).

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
def leftIso : tensorLeft K ⋙ hoFunctor ≅ hoFunctor ⋙ tensorLeft (hoFunctor.obj K) :=
  NatIso.ofComponents (fun A => (Functor.Monoidal.μIso hoFunctor K A).symm) (fun {A B} g => by
    simp only [Functor.comp_map, Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (Functor.LaxMonoidal.μ_natural_right hoFunctor K g).symm)

/-- `h(K ⊗ -) ⊣ Fun(K, N(-))`, read through `h(K ⊗ A) ≅ hK × hA`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
def adj1 : hoFunctor ⋙ tensorLeft (hoFunctor.obj K) ⊣ nerveFunctor ⋙ ihom K :=
  ((ihom.adjunction K).comp nerveAdjunction).ofNatIsoLeft (leftIso K)

/-- `hK × h(-) ⊣ N(Fun(hK, -))`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
def adj2 : hoFunctor ⋙ tensorLeft (hoFunctor.obj K) ⊣ ihom (hoFunctor.obj K) ⋙ nerveFunctor :=
  nerveAdjunction.comp (ihom.adjunction (hoFunctor.obj K))

/-- `Fun(K, N D) ≅ N(Fun(hK, D))`, by uniqueness of right adjoints.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
def expIso : nerveFunctor ⋙ ihom K ≅ ihom (hoFunctor.obj K) ⋙ nerveFunctor :=
  Adjunction.rightAdjointUniq (adj1 K) (adj2 K)

/-- Under `expIso`, the constant-diagram map `N D ⟶ Fun(K, N D)` is the nerve of the
constant-functor map `D ⥤ Fun(hK, D)`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem curry_snd_comp_expIso (D : Cat.{u, u}) :
    curry (snd K (nerveFunctor.obj D)) ≫ (expIso K).hom.app D =
      nerveFunctor.map (curry (snd (hoFunctor.obj K) D)) := by
  apply ((adj2 K).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, expIso]
  erw [Adjunction.homEquiv_symm_rightAdjointUniq_hom_app (adj1 K) (adj2 K) D]
  rw [Adjunction.homEquiv_counit]
  simp only [adj1, adj2, leftIso, Adjunction.ofNatIsoLeft_counit, Adjunction.comp_counit_app,
    NatTrans.comp_app, Functor.whiskerLeft_app, NatIso.ofComponents_inv_app, Iso.symm_inv,
    Functor.comp_obj, Functor.comp_map]
  change hoFunctor.obj K ◁ hoFunctor.map (curry (snd K (nerveFunctor.obj D))) ≫
      Functor.LaxMonoidal.μ hoFunctor K _ ≫ hoFunctor.map ((ihom.ev K).app _) ≫
        nerveAdjunction.counit.app D =
    hoFunctor.obj K ◁ hoFunctor.map (nerveFunctor.map (curry (snd (hoFunctor.obj K) D))) ≫
      hoFunctor.obj K ◁ nerveAdjunction.counit.app _ ≫ (ihom.ev (hoFunctor.obj K)).app D
  rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp_assoc, ← uncurry_eq,
    uncurry_curry, ← MonoidalCategory.whiskerLeft_comp_assoc]
  erw [nerveAdjunction.counit_naturality (curry (snd (hoFunctor.obj K) D))]
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ← uncurry_eq, uncurry_curry]
  erw [Functor.Monoidal.μ_snd_assoc]
  exact (whiskerLeft_snd _ _).symm

end Exp

/-- A limit cone of `h(N D)` over a discrete diagram (finite or not) is a product cone in the sense
of
`SSet.IsProductCone`: through `expIso`, `h(N D^K) ≃ Fun(hK, D)`, where limits of constant
diagrams are computed pointwise.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem isProductCone_nerve (D : Type u) [Category.{u} D] {ι : Type}
    {F : Discrete ι ⥤ hoFunctor.obj (nerve D)} (c : Cone F) (hc : IsLimit c) :
    IsProductCone c := by
  intro K
  let E := (expIso K).app (Cat.of D)
  let e := hoFunctor.mapIso E ≪≫ asIso (nerveAdjunction.counit.app
    ((ihom (hoFunctor.obj K)).obj (Cat.of D)))
  let Ψ := e.hom.toFunctor
  have : Ψ.IsEquivalence := (Cat.equivOfIso e).isEquivalence_functor
  have h3 : hoFunctor.map (curry (snd K (nerveFunctor.obj (Cat.of D)))) ≫ e.hom =
      nerveAdjunction.counit.app (Cat.of D) ≫ curry (snd (hoFunctor.obj K) (Cat.of D)) := by
    have h := congrArg (fun f => hoFunctor.map f ≫ nerveAdjunction.counit.app
      ((ihom (hoFunctor.obj K)).obj (Cat.of D))) (curry_snd_comp_expIso K (Cat.of D))
    simp only [Functor.map_comp, Category.assoc] at h
    exact h.trans (nerveAdjunction.counit.naturality _)
  have key : (hoFunctor.map (curry (snd K (nerveFunctor.obj (Cat.of D))))).toFunctor ⋙ Ψ =
      (nerveAdjunction.counit.app (Cat.of D)).toFunctor ⋙
        (curry (snd (hoFunctor.obj K) (Cat.of D))).toFunctor :=
    congrArg Cat.Hom.toFunctor h3
  have pε : PreservesLimitsOfSize.{0, 0}
      (Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of D)))).functor :=
    preservesLimitsOfSize_shrink.{0, u, 0, u} _
  have rΨ' : ReflectsLimitsOfSize.{u, u} Ψ := Functor.reflectsLimits_of_isEquivalence Ψ
  have rΨ : ReflectsLimitsOfSize.{0, 0} Ψ := reflectsLimitsOfSize_shrink.{0, u, 0, u} Ψ
  have hε : IsLimit ((nerveAdjunction.counit.app (Cat.of D)).toFunctor.mapCone c) :=
    ((pε.preservesLimitsOfShape (J := Discrete ι)).preservesLimit (K := F)).preserves hc |>.some
  have hP : IsLimit (((nerveAdjunction.counit.app (Cat.of D)).toFunctor ⋙
      (curry (snd (hoFunctor.obj K) (Cat.of D))).toFunctor).mapCone c) :=
    evaluationJointlyReflectsLimits _ fun k => hε
  rw [← key] at hP
  have hΨ : IsLimit (Ψ.mapCone
      ((hoFunctor.map (curry (snd K (nerveFunctor.obj (Cat.of D))))).toFunctor.mapCone c)) :=
    hP.ofIsoLimit (Functor.mapConeMapCone c).symm
  exact ((rΨ.reflectsLimitsOfShape (J := Discrete ι)).reflectsLimit
    (K := F ⋙ (hoFunctor.map (curry (snd K (nerveFunctor.obj (Cat.of D))))).toFunctor)).reflects hΨ

/-- The constant functor `N(Fin_*) ⟶ N(P)` at the top `11`: the trivial monoid of `N(P)`.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
def constTop : nerve (AsSmall.{0} FinBasedSet.Skel) ⟶ nerve P :=
  nerveMap ((Functor.const (AsSmall.{0} FinBasedSet.Skel)).obj topP)

/-- The homotopy category `h(N P)` is thin.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem hom_subsingleton (a b : hoFunctor.obj (nerve P)) (f g : a ⟶ b) : f = g := by
  have : (nerveAdjunction.counit.app (Cat.of P)).toFunctor.IsEquivalence :=
    (Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of P)))).isEquivalence_functor
  apply (nerveAdjunction.counit.app (Cat.of P)).toFunctor.map_injective
  exact Subsingleton.elim (α := ((_ : P) ⟶ (_ : P))) _ _

/-- The declaration holds at the instance, (1): the constant functor at the top `11` of `P` is a
commutative monoid object of `N(P)` (degenerate: the trivial monoid), though `N(P)` does not admit
finite products (`not_hasFiniteProducts`).
See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem isSegalCommMonoid_constTop : IsSegalCommMonoid constTop := by
  intro n
  refine isProductCone_nerve P _ ?_
  exact { lift := fun s => Truncated.HomotopyCategory.homMk
            (nerve.homEquiv.symm (homOfLE (le_topP (nerveEquiv s.pt.as.as)))).toTruncated
          fac := fun _ _ => hom_subsingleton _ _ _ _
          uniq := fun _ _ _ => hom_subsingleton _ _ _ _ }

/-- The same instance for `CMon(X)`: the vertex `N(const 11)` of `Fun(Fin_*, N(P))` lies in
`commMonoidObjects (N P)`, though `N(P)` does not admit finite products.
See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-def-e-monoid. -/
theorem mem_commMonoidObjects_constTop :
    diagramVertex constTop ∈ (commMonoidObjects (nerve P)).obj (op ⦋0⦌) := fun f => by
  have hv : homOfVertex (diagramVertex constTop) = constTop := by
    simp [homOfVertex, diagramVertex]
  rw [show f = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _]
  simpa only [op_id, CategoryTheory.Functor.map_id, id_apply, hv] using isSegalCommMonoid_constTop

end EMonoidWidening
