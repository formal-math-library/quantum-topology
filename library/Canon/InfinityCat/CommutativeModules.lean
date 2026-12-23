import Canon.InfinityCat.OperadAlgebra
import Canon.InfinityCat.SemiInert
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Modules over commutative algebra objects

For `q : C ⟶ N(Fin_*)`, the family `Mod(C)^⊗` of modules over commutative algebra objects is
the module construction of operads at the commutative operad.  An object over `⟨n⟩` and an
algebra `A` is a functor, over `N(Fin_*)`, on the semi-inert maps out of `⟨n⟩`: at a map to
`⟨k⟩` its value is the family that has a module at each point in the image and `A` at the others.
On null maps it is `A` itself, and it carries inert morphisms to inert morphisms.

## Main definitions

* `InfinityCat.commutativeModules q`: the simplicial set `Mod(C)^⊗`, with `toAlgebras` and
  `toFinPointed` to the two factors of the base, `proj` to their product and `forget` to `C`.
* `InfinityCat.commutativeModulesOver q A`: the fibre `Mod_A(C)^⊗`, with its map to `N(Fin_*)`.
* `InfinityCat.regularAlgebra q A`: `A` as an algebra in the modules over `A`, a section of the
  projection to `N(Fin_*)`, and `InfinityCat.regularModule q A`: its object over `⟨1⟩`, the
  module `A` over itself.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The simplicial subset of `X ⊗ K` of the pairs with the same image in `S`: the fibre product
of two maps to `S`. -/
def matchedPairs {X K S : SSet.{u}} (f : X ⟶ S) (g : K ⟶ S) : (X ⊗ K).Subcomplex where
  obj Δ := {p | f.app Δ p.1 = g.app Δ p.2}
  map {U V} α p hp := by
    change f.app V (X.map α p.1) = g.app V (K.map α p.2)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact congrArg _ hp

/-- Fibre products are functorial in the first factor. -/
def matchedPairs.map {X Y K S : SSet.{u}} (φ : Y ⟶ X) (f : X ⟶ S) (g : K ⟶ S) :
    (matchedPairs (φ ≫ f) g : SSet.{u}) ⟶ matchedPairs f g :=
  Subcomplex.lift ((matchedPairs (φ ≫ f) g).ι ≫ φ ▷ K) (by
    rintro Δ _ ⟨p, rfl⟩
    exact p.2)

variable {C : SSet.{u}} (q : C ⟶ NFin.{u})

/-- Evaluation of a commutative algebra object at a pointed finite set. -/
noncomputable def algebraEval :
    (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⊗ NFin.{u} ⟶ C :=
  lift (snd _ _) (fst _ _ ≫ (operadAlgebras (𝟙 NFin.{u}) q).ι) ≫ (ihom.ev NFin.{u}).app C

/-- An `n`-simplex of `Mod(C)^⊗`: an `n`-simplex of pointed finite sets, an `n`-simplex of
commutative algebra objects, and a map over `N(Fin_*)` on the semi-inert maps out of the first,
which is given by the second on null maps and which at each vertex carries inert morphisms to
inert morphisms.

See more: lurie-ha p.593 ; lurie-ha p.389 ; lurie-ha p.390
Convention: the universal property of the module construction, read at the simplices, with the source's `O` the commutative operad as in Definition 4.5.1.1, and the fibre product over the algebras on null maps as the last conditions. -/
structure CommutativeModuleSimplex (n : SimplexCategory) : Type u where
  /-- The simplex of pointed finite sets. -/
  chain : stdSimplex.{u}.obj n ⟶ NFin.{u}
  /-- The simplex of algebras. -/
  algebra : stdSimplex.{u}.obj n ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})
  /-- The map on the semi-inert maps out of the chain. -/
  map : (matchedPairs chain semiInertArrows.source : SSet.{u}) ⟶ C
  map_proj : map ≫ q =
    (matchedPairs chain semiInertArrows.source).ι ≫ snd _ _ ≫ semiInertArrows.target
  map_null : ∀ Δ (p : (matchedPairs chain semiInertArrows.source : SSet.{u}).obj Δ),
    p.1.2 ∈ semiInertArrows.null.obj Δ →
      map.app Δ p = (algebraEval q).app Δ
        (algebra.app Δ p.1.1, semiInertArrows.target.app Δ p.1.2)
  map_inert : ∀ (v : (stdSimplex.{u}.obj n) _⦋0⦌)
    (p : (matchedPairs chain semiInertArrows.source : SSet.{u}) _⦋1⦌),
    p.1.1 = (stdSimplex.{u}.obj n).σ 0 v →
      NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2) →
        IsCoCartesianEdge q (map.app _ p)

namespace CommutativeModuleSimplex

variable {q}

/-- The simplex induced on a face or degeneracy. -/
noncomputable def restrict {m n : SimplexCategory} (α : m ⟶ n)
    (x : CommutativeModuleSimplex q n) : CommutativeModuleSimplex q m where
  chain := stdSimplex.map α ≫ x.chain
  algebra := stdSimplex.map α ≫ x.algebra
  map := matchedPairs.map (stdSimplex.map α) x.chain semiInertArrows.source ≫ x.map
  map_proj := by
    rw [Category.assoc, x.map_proj]
    rfl
  map_null Δ p hp := x.map_null Δ _ hp
  map_inert v p hv hp := x.map_inert ((stdSimplex.map α).app _ v) _
    ((congrArg ((stdSimplex.map α).app _) hv).trans
      (NatTrans.naturality_apply (stdSimplex.map α) (SimplexCategory.σ 0).op v)) hp

/-- Two simplices with the same chain, the same algebras and the same values are equal. -/
@[ext (iff := false)]
theorem ext {n : SimplexCategory} {x y : CommutativeModuleSimplex q n} (h : x.chain = y.chain)
    (h' : x.algebra = y.algebra)
    (h'' : ∀ Δ (p : (matchedPairs x.chain semiInertArrows.source : SSet.{u}).obj Δ)
      (p' : (matchedPairs y.chain semiInertArrows.source : SSet.{u}).obj Δ),
      p.1 = p'.1 → x.map.app Δ p = y.map.app Δ p') : x = y := by
  obtain ⟨c, a, f, _, _, _⟩ := x
  obtain ⟨c', a', f', _, _, _⟩ := y
  obtain rfl : c = c' := h
  obtain rfl : a = a' := h'
  obtain rfl : f = f' := by
    ext Δ p
    exact h'' Δ p p rfl
  rfl

end CommutativeModuleSimplex

/-- The simplicial set `Mod(C)^⊗` of *modules over commutative algebra objects* in
`q : C ⟶ N(Fin_*)`: the operadic module construction for the commutative operad.  An
`n`-simplex consists of an `n`-simplex `σ` of `N(Fin_*)`, an `n`-simplex of commutative algebra
objects, and a map from the fibre product of `σ` and the source of semi-inert maps to `C`, over
the target of semi-inert maps, that restricts to the algebras on null maps and at each vertex
sends inert morphisms to inert morphisms.

See more: lurie-ha p.593 ; lurie-ha p.390 ; lurie-ha p.389
Convention: the source's fibre product over the algebras on null maps is written out in place; `q` may be any map to `N(Fin_*)`, symmetric monoidal infinity-categories being the case in use. -/
noncomputable def commutativeModules : SSet.{u} where
  obj n := CommutativeModuleSimplex q n.unop
  map α := TypeCat.ofHom fun x => x.restrict α.unop
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have e : stdSimplex.{u}.map (𝟙 n.unop) = 𝟙 _ := stdSimplex.{u}.map_id n.unop
    refine CommutativeModuleSimplex.ext ?_ ?_ fun Δ p p' h => ?_
    · exact (congrArg (· ≫ x.chain) e).trans (Category.id_comp _)
    · exact (congrArg (· ≫ x.algebra) e).trans (Category.id_comp _)
    · exact congrArg (x.map.app Δ)
        (Subtype.ext ((congrArg (fun φ : stdSimplex.{u}.obj n.unop ⟶ stdSimplex.obj n.unop =>
          (φ.app Δ p.1.1, p.1.2)) e).trans h))
  map_comp {k l m} α β := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have e : stdSimplex.{u}.map (β.unop ≫ α.unop) = stdSimplex.map β.unop ≫ stdSimplex.map α.unop :=
      stdSimplex.{u}.map_comp β.unop α.unop
    refine CommutativeModuleSimplex.ext ?_ ?_ fun Δ p p' h => ?_
    · exact (congrArg (· ≫ x.chain) e).trans (Category.assoc _ _ _)
    · exact (congrArg (· ≫ x.algebra) e).trans (Category.assoc _ _ _)
    · refine congrArg (x.map.app Δ) (Subtype.ext ?_)
      exact (congrArg (fun φ => (φ.app Δ p.1.1, p.1.2)) e).trans
        (congrArg (fun t => ((stdSimplex.map α.unop).app Δ ((stdSimplex.map β.unop).app Δ t.1), t.2)) h)

namespace commutativeModules

/-- The algebra over which a module lives. -/
noncomputable def toAlgebras :
    commutativeModules q ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) where
  app n := TypeCat.ofHom fun x => yonedaEquiv x.algebra
  naturality m n α := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (yonedaEquiv_naturality α.unop x.algebra).symm

/-- The pointed finite set over which an object of `Mod(C)^⊗` lives. -/
noncomputable def toFinPointed : commutativeModules q ⟶ NFin.{u} where
  app n := TypeCat.ofHom fun x => yonedaEquiv x.chain
  naturality m n α := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (yonedaEquiv_naturality α.unop x.chain).symm

/-- The projection `Mod(C)^⊗ ⟶ CAlg(C) × N(Fin_*)`.

See more: lurie-ha p.601 ; lurie-ha p.390
Convention: the two factors are in the order of the theorem, algebras first. -/
noncomputable def proj :
    commutativeModules q ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⊗ NFin.{u} :=
  lift (toAlgebras q) (toFinPointed q)

variable {q} in
/-- The point of the fibre product over which the underlying simplex of a module is read off:
the simplex itself with the identity maps along its chain. -/
noncomputable def diagonalPoint {n : SimplexCategory} (x : CommutativeModuleSimplex q n) :
    (matchedPairs x.chain semiInertArrows.source : SSet.{u}).obj (op n) :=
  ⟨(stdSimplex.objEquiv.symm (𝟙 n), semiInertArrows.diagonal.app _ (yonedaEquiv x.chain)), rfl⟩

/-- The forgetful map `Mod(C)^⊗ ⟶ C`: the value of a module at the identity maps.

See more: lurie-ha p.424
Convention: the source's `O` is the commutative operad; composition with the diagonal from `N(Fin_*)` to the semi-inert maps. -/
noncomputable def forget : commutativeModules q ⟶ C where
  app n := TypeCat.ofHom fun x => x.map.app n (diagonalPoint x)
  naturality m n α := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change ((matchedPairs.map (stdSimplex.map α.unop) x.chain semiInertArrows.source ≫ x.map).app
      n (diagonalPoint (x.restrict α.unop))) = C.map α (x.map.app m (diagonalPoint x))
    rw [← NatTrans.naturality_apply]
    refine congrArg (x.map.app n) (Subtype.ext (Prod.ext ?_ ?_))
    · change stdSimplex.objEquiv.symm (𝟙 _ ≫ α.unop) = stdSimplex.objEquiv.symm (α.unop ≫ 𝟙 _)
      rw [Category.id_comp, Category.comp_id]
    · change semiInertArrows.diagonal.app n (yonedaEquiv (stdSimplex.map α.unop ≫ x.chain)) = _
      rw [← yonedaEquiv_naturality]
      exact NatTrans.naturality_apply semiInertArrows.diagonal α _

end commutativeModules

variable (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)

/-- The operad `Mod_A(C)^⊗` of modules over the commutative algebra object `A`: the fibre of
`Mod(C)^⊗` over `A`.  Its underlying infinity-category, over `⟨1⟩`, is `Mod_A(C)`.

See more: lurie-ha p.593 ; lurie-ha p.390 -/
noncomputable abbrev commutativeModulesOver : (commutativeModules q).Subcomplex :=
  fibre (commutativeModules.toAlgebras q) A

/-- The projection `Mod_A(C)^⊗ ⟶ N(Fin_*)` of the operad of modules over `A`.

See more: lurie-ha p.593 ; lurie-ha p.390 -/
noncomputable def commutativeModulesOver.proj :
    (commutativeModulesOver q A : SSet.{u}) ⟶ NFin.{u} :=
  (commutativeModulesOver q A).ι ≫ commutativeModules.toFinPointed q

/-- A map to `Mod(C)^⊗` whose algebras are all `A` has its values in the fibre over `A`. -/
theorem commutativeModulesOver.range_le {X : SSet.{u}} (φ : X ⟶ commutativeModules q)
    (h : φ ≫ commutativeModules.toAlgebras q = SSet.const A) :
    Subcomplex.range φ ≤ commutativeModulesOver q A :=
  range_le_fibre _ A _ h

variable {q A} in
/-- An object of `Mod(C)^⊗` with algebra `A` lies in the fibre over `A`. -/
theorem commutativeModulesOver.mem_of_algebra_eq {x : CommutativeModuleSimplex q ⦋0⦌}
    (h : x.algebra = SSet.const A) : x ∈ (commutativeModulesOver q A).obj (op ⦋0⦌) :=
  (vertex_mem_fibre_iff _ _ _).2 ((congrArg yonedaEquiv h).trans (yonedaEquiv_const A))

variable {q A} in
/-- An object of `Mod_A(C)^⊗` with chain `⟨1⟩` lies in the underlying infinity-category. -/
theorem commutativeModulesOver.mem_underlying {x : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌}
    (h : CommutativeModuleSimplex.chain (q := q) x.1 = SSet.const (NFin.pt 1)) :
    x ∈ (underlying (commutativeModulesOver.proj q A)).obj (op ⦋0⦌) :=
  (vertex_mem_fibre_iff _ _ _).2 ((congrArg yonedaEquiv h).trans (yonedaEquiv_const _))

/-- The commutative algebra object `A` as a map `N(Fin_*) ⟶ C`. -/
noncomputable def algebraSection : NFin.{u} ⟶ C :=
  (homVertexEquiv NFin.{u} C).symm A.1

/-- An algebra is a map of operads. -/
theorem isOperadMap_algebraSection : IsOperadMap (𝟙 NFin.{u}) q (algebraSection q A) := by
  have h := A.2.2 (𝟙 _)
  rwa [op_id, Functor.map_id_apply] at h

/-- The simplex of `Mod(C)^⊗` over `A` and a chain `c` whose value at a semi-inert map out of
the chain is the value of `A` at the target of the map. -/
noncomputable def regularAlgebraSimplex {n : SimplexCategory}
    (c : stdSimplex.{u}.obj n ⟶ NFin.{u}) : CommutativeModuleSimplex q n where
  chain := c
  algebra := SSet.const A
  map := (matchedPairs _ semiInertArrows.source).ι ≫ snd _ _ ≫ semiInertArrows.target ≫
    algebraSection q A
  map_proj := by
    simp only [Category.assoc, (isOperadMap_algebraSection q A).1, Category.comp_id]
  map_null Δ p _ := by
    change _ = ((lift (const A) (𝟙 NFin.{u}) ≫ algebraEval q).app Δ
      (semiInertArrows.target.app Δ p.1.2))
    rw [show lift (const A) (𝟙 NFin.{u}) ≫ algebraEval q = algebraSection q A from ?_]
    · rfl
    · rfl
  map_inert v p _ hp :=
    ((isOperadMap_algebraSection q A).2 _ ⟨hp, fun n σ₀ τ h _ =>
      ⟨τ, (h.symm.trans (Category.comp_id σ₀)), Category.comp_id τ⟩⟩).2

/-- The regular module as a simplex of `Mod(C)^⊗`. -/
noncomputable abbrev regularModuleSimplex : CommutativeModuleSimplex q ⦋0⦌ :=
  regularAlgebraSimplex q A (SSet.const (NFin.pt 1))

/-- The *algebra `A` in the modules over `A`*: the section of `Mod_A(C)^⊗ ⟶ N(Fin_*)` obtained
by composing the target map on semi-inert maps with `A`.  It is defined for every `q`; it is an
algebra, carrying inert maps to coCartesian edges, when `q` is an inner fibration.

See more: lurie-ha p.437 ; lurie-ha p.438
Convention: the source's `O` is the commutative operad, so its evaluation at the target of semi-inert maps is composed with `A` on every chain of pointed sets. -/
noncomputable def regularAlgebra : NFin.{u} ⟶ (commutativeModulesOver q A : SSet.{u}) :=
  Subcomplex.lift
    { app := fun _ => TypeCat.ofHom fun σ => regularAlgebraSimplex q A (yonedaEquiv.symm σ)
      naturality := fun m n α => by
        refine ConcreteCategory.hom_ext _ _ fun σ => ?_
        refine CommutativeModuleSimplex.ext ?_ ?_ fun Δ p p' h => ?_
        · exact yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
            (yonedaEquiv_naturality α.unop _ ▸
              congrArg (NFin.{u}.map α) (Equiv.apply_symm_apply yonedaEquiv σ).symm))
        · exact (comp_const _ _).symm
        · obtain ⟨⟨a, b⟩, _⟩ := p
          obtain ⟨⟨a', b'⟩, _⟩ := p'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          rfl }
    (commutativeModulesOver.range_le q A _ (by
      ext n σ
      rfl))

/-- The *regular module*: the algebra `A` in the modules over `A`, evaluated at the object `⟨1⟩`
of the commutative operad, written with the constant chain and with its values, those of `A` at
the targets of semi-inert maps.  It is the object of `Mod_A(C)` that stands for `A` as a module
over itself.

See more: lurie-ha p.438 ; lurie-ha p.437
Convention: the source's `O` is the commutative operad and its object `⟨1⟩`; as a functor on semi-inert maps the module is the composite of the target map with `A`; `q` may be any map to `N(Fin_*)`, a fibration of operads being the case in the source. -/
noncomputable def regularModule :
    (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌ :=
  ⟨⟨{ ((regularAlgebra q A).app _ (NFin.pt 1)).1 with
        chain := SSet.const (NFin.pt 1)
        map := (regularModuleSimplex q A).map },
      commutativeModulesOver.mem_of_algebra_eq rfl⟩,
    commutativeModulesOver.mem_underlying rfl⟩

end InfinityCat
