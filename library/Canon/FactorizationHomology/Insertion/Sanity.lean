import Canon.FactorizationHomology.Insertion
import Canon.FactorizationHomology.MarkedSurface
import Canon.Lemmas.FactorizationHomology.EmptyImage
import Canon.Lemmas.FactorizationHomology.Insertion
import Canon.Lemmas.FactorizationHomology.InsertionIsotopy
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraMonoidal

/-!
# Tests for the functor of an embedding of discs

No factorization homology with values in `PrTensor.PrOp k` is built in this library: that
locally presentable linear categories form a symmetric monoidal ∞-category in which the left Kan
extension from disks exists is a theorem of the sources.  So the functor of an embedding of
discs is tested by what fails it and by its properties.

* A non-example: over a nontrivial ring the zero algebra sends every embedding of `n` planes to
  the functor of `n` variables from the zero category to the zero category, and the plane to
  the zero category, but this functor is not the functor of the embedding, because the zero
  algebra is not a factorization homology
  (`sendsPlanesTo_zeroAlgebra_and_not_isInsertionFunctor`); it also sends the projections of
  `n` planes to the projections of `n` copies of the zero category
  (`sendsPlaneProjectionsTo_zeroAlgebra_and_not_isInsertionFunctor`).
* A non-example: for the map that is constant at a category `C` no functor is the functor of an
  embedding (`not_isInsertionFunctor_const`), although it sends an embedding of one plane to
  the identity functor of `C` and to no other functor
  (`sendsPlanesTo_const_iff_and_not_isInsertionFunctor`).
* A non-example: overlapping discs have no functor (`not_isInsertionFunctor_of_eq`).
* The categories are the values of the map on the plane and on the surface, and the value on
  the family of `n` planes is the family of `n` copies of the first
  (`app_pt_of_isInsertionFunctor`, `app_vertex_of_isInsertionFunctor`); the categories and
  the functor are unique (`cat_eq_of_isInsertionFunctor`, `eq_of_isInsertionFunctor`).
* For no disc the functor is the distinguished object of the surface
  (`isDistinguishedObject_of_isInsertionFunctor`).
* For one disc and the identity embedding of the plane the functor is the identity functor of
  the coefficient category (`isInsertionFunctor_id`).
* Naturality: composing the embedding of the discs with an embedding of the surface in another
  surface composes the functor with the functor of that embedding, up to isomorphism
  (`nonempty_iso_of_isInsertionFunctor_comp`).
* The `i`-th variable belongs to the `i`-th disc: permuting the discs permutes the variables
  of the functor, up to isomorphism (`nonempty_iso_of_isInsertionFunctor_perm`).
* A factorization homology that sends the family of `n` planes, with its projections, to the
  family of `n` copies of `A` has exactly one functor for every embedding of `n` planes
  (`existsUnique_isInsertionFunctor`).
* Isotopy: the spaces of embeddings count.  Two embeddings of `n` discs joined by a continuous
  family of embeddings have isomorphic functors (`nonempty_iso_of_isInsertionFunctor_isotopy`);
  so the functor of a translation of the framed plane is isomorphic to the identity functor
  (`nonempty_iso_eval_of_isInsertionFunctor_planeTranslation`).
-/

namespace FactorizationHomology.InsertionSanity

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat PrTensor

universe w

variable {k : Type w} [CommRing k]

/-- **Non-example.**  Over a nontrivial ring, the zero algebra sends the plane to the zero
category and every embedding of `n` planes in a surface `S` to the functor of `n` variables
from the zero category to the zero category, but this functor is not the functor of the
embedding: the zero algebra is not a factorization homology, because it is not symmetric
monoidal. -/
theorem sendsPlanesTo_zeroAlgebra_and_not_isInsertionFunctor (k : Type w) [CommRing k]
    [Nontrivial k] (s : Bool) {n : ℕ} {S : Surface.{w + 1} s}
    (e : Fin n → (Surface.plane.{w + 1} s ⟶ S))
    (he : ∀ i j, i ≠ j → Disjoint (Set.range (Surface.Hom.toContinuousMap (e i)))
      (Set.range (Surface.Hom.toContinuousMap (e j))))
    (G : (Fin n → (PrCat.zero.{w} k).carrier) ⥤ (PrCat.zero.{w} k).carrier) :
    (zeroAlgebra k s).app _ (Mfld2Op.pt (Surface.plane.{w + 1} s)) = PrOp.pt (PrCat.zero k) ∧
      SendsPlanesTo (zeroAlgebra k s) e (PrCat.zero k) (PrCat.zero k) G ∧
      ¬ IsInsertionFunctor (zeroAlgebra k s) e (PrCat.zero k) (PrCat.zero k) G :=
  ⟨(sendsPlanesTo_zeroAlgebra k s (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
      ((Functor.const _).obj (Functor.empty _))).app_pt,
    sendsPlanesTo_zeroAlgebra k s e he G,
    fun h => not_isSymMonFunctor_zeroAlgebra k s h.1.2.1⟩

/-- **Non-example, the projections.**  Over a nontrivial ring, the zero algebra sends, for
every `i`, the projection of the family of `n` planes to its `i`-th plane to the projection of
the family of `n` copies of the zero category to its `i`-th member; and still no functor is
the functor of an embedding of `n` planes for it. -/
theorem sendsPlaneProjectionsTo_zeroAlgebra_and_not_isInsertionFunctor (k : Type w) [CommRing k]
    [Nontrivial k] (s : Bool) (n : ℕ) :
    SendsPlaneProjectionsTo (zeroAlgebra k s) n (PrCat.zero k) ∧
      ∀ {S : Surface.{w + 1} s} (e : Fin n → (Surface.plane.{w + 1} s ⟶ S))
        (G : (Fin n → (PrCat.zero.{w} k).carrier) ⥤ (PrCat.zero.{w} k).carrier),
        ¬ IsInsertionFunctor (zeroAlgebra k s) e (PrCat.zero k) (PrCat.zero k) G :=
  ⟨sendsPlaneProjectionsTo_zeroAlgebra k s n,
    fun _ _ h => not_isSymMonFunctor_zeroAlgebra k s h.1.2.1⟩

/-- **Non-example.**  For a map that is constant at a category no functor is the functor of an
embedding of discs: the map is not a factorization homology, since it sends the empty family
of surfaces to that category and not to the empty family of categories. -/
theorem not_isInsertionFunctor_const {s : Bool} {n : ℕ} {S : Surface.{w + 1} s}
    (C : Pr.{w, w, w+1} k) (e : Fin n → (Surface.plane.{w + 1} s ⟶ S)) (A M : Pr.{w, w, w+1} k)
    (G : (Fin n → A.carrier) ⥤ M.carrier) :
    ¬ IsInsertionFunctor (SSet.const (PrOp.pt C) : (Mfld2Op.{w + 1} s).1 ⟶ PrOp.{w} k)
      e A M G := by
  intro h
  obtain ⟨N, P, hP⟩ := exists_sendsEmptyTo h.1.2.1.1 S
  have h₁ := congrArg ((PrOp.{w} k).δ 1) hP
  rw [PrOp.δ_one_edge, ← SSet.δ_naturality_apply] at h₁
  have h₂ : PrOp.vertex (PrOp.Fam.single C) = PrOp.vertex (PrOp.Fam.empty k) :=
    Eq.trans (by simp [SSet.const, PrOp.pt]) h₁
  exact absurd (congrArg Sigma.fst (PrOp.vertex_injective h₂)) Nat.one_ne_zero

/-- **Non-example, the functor matters.**  The map from the ∞-category of surfaces to `PrOp k`
that is constant at a category `C` sends every embedding of one plane to the identity functor
of `C`, as the functor of one variable `(V) ↦ V`, and to no other functor; and this functor is
not the functor of the embedding, the constant map being no factorization homology. -/
theorem sendsPlanesTo_const_iff_and_not_isInsertionFunctor {s : Bool} {S : Surface.{w + 1} s}
    (C : Pr.{w, w, w+1} k) (e : Fin 1 → (Surface.plane.{w + 1} s ⟶ S))
    (G : (Fin 1 → C.carrier) ⥤ C.carrier) :
    (SendsPlanesTo (SSet.const (PrOp.pt C) : (Mfld2Op.{w + 1} s).1 ⟶ PrOp.{w} k) e C C G ↔
        G = Pi.eval (fun _ : Fin 1 => C.carrier) 0) ∧
      ¬ IsInsertionFunctor (SSet.const (PrOp.pt C) : (Mfld2Op.{w + 1} s).1 ⟶ PrOp.{w} k)
        e C C G :=
  ⟨FactorizationHomology.sendsPlanesTo_const_iff C e G, not_isInsertionFunctor_const C e C C G⟩

variable {s : Bool} {𝔽 : (Mfld2Op.{w + 1} s).1 ⟶ PrOp.{w} k} {n : ℕ} {S T : Surface.{w + 1} s}
  {e : Fin n → (Surface.plane.{w + 1} s ⟶ S)} {A M N : Pr.{w, w, w+1} k}
  {G : (Fin n → A.carrier) ⥤ M.carrier}

/-- **Non-example.**  Discs that overlap have no functor: if two of the embeddings of the plane
are equal, nothing is the functor of the embedding. -/
theorem not_isInsertionFunctor_of_eq {i j : Fin n} (hij : i ≠ j) (h : e i = e j) :
    ¬ IsInsertionFunctor 𝔽 e A M G :=
  fun h' => not_sendsPlanesTo_of_eq hij h h'.2.2.2

/-- The category of the variables is the value of the map on the plane, and the category of
the values is the value of the map on the surface. -/
theorem app_pt_of_isInsertionFunctor (h : IsInsertionFunctor 𝔽 e A M G) :
    𝔽.app _ (Mfld2Op.pt (Surface.plane.{w + 1} s)) = PrOp.pt A ∧
      𝔽.app _ (Mfld2Op.pt S) = PrOp.pt M :=
  ⟨h.2.1, h.2.2.2.app_pt⟩

/-- The value of the map on the family of `n` planes is the family of `n` copies of the
category of the variables. -/
theorem app_vertex_of_isInsertionFunctor (h : IsInsertionFunctor 𝔽 e A M G) :
    𝔽.app _ (OperadicNerve.vertex (OperadicNerve.Fam.copies (Surface.forget.{w + 1} s)
      (Surface.continuous_comp.{w + 1} s) n (Surface.plane s))) =
      PrOp.vertex (PrOp.Fam.of fun _ : Fin n => A) :=
  h.2.2.2.app_vertex

/-- The two categories of the functor of an embedding are unique. -/
theorem cat_eq_of_isInsertionFunctor {A' M' : Pr.{w, w, w+1} k}
    {G' : (Fin n → A'.carrier) ⥤ M'.carrier} (h : IsInsertionFunctor 𝔽 e A M G)
    (h' : IsInsertionFunctor 𝔽 e A' M' G') : A = A' ∧ M = M' :=
  ⟨PrOp.pt_injective (h.2.1.symm.trans h'.2.1),
    PrOp.pt_injective (h.2.2.2.app_pt.symm.trans h'.2.2.2.app_pt)⟩

/-- The functor of an embedding is unique. -/
theorem eq_of_isInsertionFunctor {G' : (Fin n → A.carrier) ⥤ M.carrier}
    (h : IsInsertionFunctor 𝔽 e A M G) (h' : IsInsertionFunctor 𝔽 e A M G') : G = G' :=
  h.2.2.2.eq h'.2.2.2

/-- **No disc.**  For `n = 0` the functor of the embedding, a functor of no variable, is the
distinguished object of the surface. -/
theorem isDistinguishedObject_of_isInsertionFunctor {e : Fin 0 → (Surface.plane.{w + 1} s ⟶ S)}
    {G : (Fin 0 → A.carrier) ⥤ M.carrier} (h : IsInsertionFunctor 𝔽 e A M G) :
    IsDistinguishedObject 𝔽 S M (G.obj fun i => i.elim0) :=
  ⟨h.1, h.2.2.2.sendsEmptyTo⟩

/-- **One disc, the identity.**  Let `𝔽` be a factorization homology with value `A` on the
plane.  The functor of the identity embedding of the plane in the plane is the identity functor
of `A`, as the functor of one variable `(V) ↦ V`. -/
theorem isInsertionFunctor_id
    (h₁ : IsDiskAlgebra s false (PrOp.proj k) ((Disk2Op.{w + 1} s false).ι ≫ 𝔽))
    (h₂ : IsSymMonFunctor (Mfld2Op.{w + 1} s).2 (PrOp.proj k) 𝔽)
    (h₃ : IsLeftKanExtendedFromDisk2.{w + 1, w} s false (PrOp.proj k) 𝔽)
    (hA : 𝔽.app _ (Mfld2Op.pt (Surface.plane.{w + 1} s)) = PrOp.pt A) :
    IsInsertionFunctor 𝔽 (fun _ : Fin 1 => 𝟙 (Surface.plane.{w + 1} s)) A A
      (Pi.eval (fun _ : Fin 1 => A.carrier) 0) :=
  ⟨⟨h₁, h₂, h₃⟩, hA, sendsPlaneProjectionsTo_one hA, sendsPlanesTo_id hA⟩

/-- **Naturality.**  Let `G` be the functor of the embedding of `n` discs in `S` with the
components `e i`, let `j` be an embedding of `S` in a surface `T`, which `𝔽` sends to the
morphism `J` from the category of `S` to the category of `T`, and let `G'` be the functor of
the composite embedding of the discs in `T`.  Then `G'` is isomorphic to `G` followed by the
functor of `J`. -/
theorem nonempty_iso_of_isInsertionFunctor_comp {G' : (Fin n → A.carrier) ⥤ N.carrier}
    (j : S ⟶ T) (J : PrOp.Fam.single M ⟶ PrOp.Fam.single N)
    (hj : 𝔽.app _ (OperadicNerve.edge (Mfld2Op.singleHom j)) = PrOp.edge J)
    (h : IsInsertionFunctor 𝔽 e A M G)
    (h' : IsInsertionFunctor 𝔽 (fun i => e i ≫ j) A N G') :
    Nonempty (G ⋙ PrOp.Fam.Hom.toFunctor J ≅ G') :=
  nonempty_iso_of_sendsPlanesTo_comp j J hj h.2.2.2 h'.2.2.2

/-- **Permuting the discs: the `i`-th variable belongs to the `i`-th disc.**  Let `G` be the
functor of the embedding of `n` discs with the components `e i`, let `σ` be a permutation, and
let `G'` be the functor of the embedding with the components `e (σ i)`.  Then `G'` is
isomorphic to `G` after the permutation of the variables: `G' (V_0, …, V_{n-1})` is
`G (W_0, …, W_{n-1})` with `W_{σ i} = V_i`, the object `V_i` being inserted on the disc
`e (σ i)` by both. -/
theorem nonempty_iso_of_isInsertionFunctor_perm {G' : (Fin n → A.carrier) ⥤ M.carrier}
    (σ : Equiv.Perm (Fin n)) (h : IsInsertionFunctor 𝔽 e A M G)
    (h' : IsInsertionFunctor 𝔽 (fun i => e (σ i)) A M G') :
    Nonempty (G' ≅ Pi.comap (fun _ : Fin n => A.carrier) σ.symm ⋙ G) :=
  nonempty_iso_of_sendsPlanesTo_perm h.2.2.1 σ h.2.2.2 h'.2.2.2

/-- **The functor of an embedding exists and is unique.**  Let `𝔽` be a factorization homology:
an algebra on the disks, symmetric monoidal, and a left Kan extension from the disks.  Let its
value on the plane be `A` and its value on the family of `n` planes the family of `n` copies of
`A`, the projections to the planes going to the projections to the copies.  Then every
embedding of `n` planes in a surface `S`, with pairwise disjoint images, has exactly one pair
of a category and a functor of `n` variables into it that is the functor of the embedding. -/
theorem existsUnique_isInsertionFunctor
    (h₁ : IsDiskAlgebra s false (PrOp.proj k) ((Disk2Op.{w + 1} s false).ι ≫ 𝔽))
    (h₂ : IsSymMonFunctor (Mfld2Op.{w + 1} s).2 (PrOp.proj k) 𝔽)
    (h₃ : IsLeftKanExtendedFromDisk2.{w + 1, w} s false (PrOp.proj k) 𝔽)
    (hA : 𝔽.app _ (Mfld2Op.pt (Surface.plane.{w + 1} s)) = PrOp.pt A)
    (hv : 𝔽.app _ (OperadicNerve.vertex (OperadicNerve.Fam.copies (Surface.forget.{w + 1} s)
      (Surface.continuous_comp.{w + 1} s) n (Surface.plane s))) =
        PrOp.vertex (PrOp.Fam.of fun _ : Fin n => A))
    (hp : SendsPlaneProjectionsTo 𝔽 n A)
    (e : Fin n → (Surface.plane.{w + 1} s ⟶ S))
    (he : ∀ i j, i ≠ j → Disjoint (Set.range (Surface.Hom.toContinuousMap (e i)))
      (Set.range (Surface.Hom.toContinuousMap (e j)))) :
    ∃! p : (M : Pr.{w, w, w+1} k) × ((Fin n → A.carrier) ⥤ M.carrier),
      IsInsertionFunctor 𝔽 e A p.1 p.2 := by
  obtain ⟨M, G, hG⟩ := exists_sendsPlanesTo h₂.1 e he hv
  refine ⟨⟨M, G⟩, ⟨⟨h₁, h₂, h₃⟩, hA, hp, hG⟩, ?_⟩
  rintro ⟨M', G'⟩ h'
  obtain rfl : M' = M := (cat_eq_of_isInsertionFunctor h' ⟨⟨h₁, h₂, h₃⟩, hA, hp, hG⟩).2
  obtain rfl : G' = G := eq_of_isInsertionFunctor h' ⟨⟨h₁, h₂, h₃⟩, hA, hp, hG⟩
  rfl

/-- **Isotopy.**  Let `ε t`, for `t` in `[0, 1]`, be embeddings of `n` discs in `S`: each disc
`ε t i` depends continuously on `t` in the space of embeddings of the plane in `S`, and at
every time the discs are pairwise disjoint.  Then the functor of the embedding `ε 0` and the
functor of the embedding `ε 1` are isomorphic: up to isomorphism the functor of an embedding
depends only on its isotopy class.  A loop of embeddings gives in this way an automorphism of
the functor. -/
theorem nonempty_iso_of_isInsertionFunctor_isotopy {G' : (Fin n → A.carrier) ⥤ M.carrier}
    (ε : unitInterval → Fin n → (Surface.plane.{w + 1} s ⟶ S))
    (hε : ∀ i, Continuous fun t => ε t i)
    (hd : ∀ t i j, i ≠ j → Disjoint (Set.range (Surface.Hom.toContinuousMap (ε t i)))
      (Set.range (Surface.Hom.toContinuousMap (ε t j))))
    (h : IsInsertionFunctor 𝔽 (ε 0) A M G) (h' : IsInsertionFunctor 𝔽 (ε 1) A M G') :
    Nonempty (G ≅ G') :=
  nonempty_iso_of_sendsPlanesTo_isotopy ε hε hd h.2.2.2 h'.2.2.2

/-- **A translated disc.**  For a factorization homology of framed surfaces, the functor of a
translation of the plane, an embedding of one disc in the plane, is isomorphic to the identity
functor of the coefficient category, the functor of one variable `(V) ↦ V`: the translations by
the vectors `t • c` are an isotopy from the identity embedding to the translation by `c`. -/
theorem nonempty_iso_eval_of_isInsertionFunctor_planeTranslation
    {𝔽 : (Mfld2Op.{w + 1} true).1 ⟶ PrOp.{w} k} {A : Pr.{w, w, w+1} k}
    {G : (Fin 1 → A.carrier) ⥤ A.carrier} (c : EuclideanSpace ℝ (Fin 2))
    (h : IsInsertionFunctor 𝔽 (fun _ : Fin 1 => Surface.planeTranslation.{w + 1} c) A A G) :
    Nonempty (G ≅ Pi.eval (fun _ : Fin 1 => A.carrier) 0) :=
  nonempty_iso_eval_of_sendsPlanesTo_planeTranslation c h.2.1 h.2.2.2

end FactorizationHomology.InsertionSanity
