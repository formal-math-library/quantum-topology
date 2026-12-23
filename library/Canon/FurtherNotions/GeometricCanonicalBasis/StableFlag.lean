import Canon.Lemmas.GeometricCanonicalBasis.FreeQuotients
import Canon.Lemmas.GeometricCanonicalBasis.SpanImage
import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Representations of a graph with a stable flag

An oriented graph has the vertices `I` and the arrows `Ω`, and `h : Ω` goes from `out h` to `inn h`.
Over a field `k` its representations on the graded vector space with parts `k ^ d i` form an affine
space `repSpace out inn k d`. A flag of type `ν : Fin m → I → ℕ` is a descending chain of graded
submodules where the quotient with number `r` is free of the rank `ν r i` in degree `i`.

The functor `stableFlagFunctor out inn k d ν` sends a scheme `T` to the set of the families over `T`
of pairs of a representation and a flag of type `ν` that it stabilises.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A flag of type `ν` in the `I`-graded module over `R` with the parts `R ^ d i`: a sequence of
graded submodules, from the whole module down to zero, each contained in the one before, such that
the quotient of the step `r` by the next one is free of rank `ν r i` in degree `i`. Over a field
these are the flags of graded subspaces whose quotients have the dimensions `ν r i`. In a flag of
type `(i, a)` the quotient `r` vanishes in all degrees but `i r` and has the dimension `a r` there:
this is the case `ν r = Pi.single (i r) (a r)`.

See more: kashiwara-saito-geometric-crystal p.16
Convention: flags descend, as those of Kashiwara and Saito, from the whole module to zero, and `ν r` gives the ranks of the quotient of the step `r` by the next one. The same steps in increasing order have the ranks in the opposite order. Type `(i, a)` is `ν r = Pi.single (i r) (a r)`. -/
@[ext]
structure PartialFlag {I : Type*} {m : ℕ} (R : Type*) [CommRing R] (d : I → ℕ)
    (ν : Fin m → I → ℕ) where
  /-- The part of degree `i` of the step `r`. -/
  sub (r : Fin (m + 1)) (i : I) : Submodule R (Fin (d i) → R)
  sub_zero (i : I) : sub 0 i = ⊤
  sub_last (i : I) : sub (Fin.last m) i = ⊥
  sub_succ_le (r : Fin m) (i : I) : sub r.succ i ≤ sub r.castSucc i
  nonempty_quotient (r : Fin m) (i : I) : Nonempty
    ((sub r.castSucc i ⧸ (sub r.succ i).submoduleOf (sub r.castSucc i)) ≃ₗ[R] (Fin (ν r i) → R))

namespace PartialFlag

variable {I : Type*} {m : ℕ} {R S S' : Type*} [CommRing R] [CommRing S] [CommRing S'] {d : I → ℕ}
  {ν : Fin m → I → ℕ}

/-- In every degree a flag has a basis in blocks such that each step is spanned by the blocks from
its own number on. -/
theorem exists_basis (V : PartialFlag R d ν) (i : I) :
    ∃ b : Module.Basis (Σ r : Fin m, Fin (ν r i)) R (Fin (d i) → R),
      ∀ r, V.sub r i = Submodule.span R (b '' {j | r.1 ≤ j.1.1}) :=
  exists_basis_of_free_quotients (V.sub_zero i) (V.sub_last i) (V.sub_succ_le · i)
    (V.nonempty_quotient · i)

/-- The flag with the given steps, if in every degree they are spanned by the blocks of a basis from
their own number on. -/
@[simps]
def ofBasis (F : Fin (m + 1) → ∀ i, Submodule R (Fin (d i) → R))
    (hF : ∀ i, ∃ b : Module.Basis (Σ r : Fin m, Fin (ν r i)) R (Fin (d i) → R),
      ∀ r, F r i = Submodule.span R (b '' {j | r.1 ≤ j.1.1})) : PartialFlag R d ν where
  sub := F
  sub_zero i := by
    obtain ⟨b, hb⟩ := hF i
    simp [hb, b.span_eq]
  sub_last i := by
    obtain ⟨b, hb⟩ := hF i
    rw [hb, show {j : Σ r, Fin (ν r i) | (Fin.last m).1 ≤ j.1.1} = ∅ from
      Set.eq_empty_of_forall_notMem fun j hj => absurd hj (not_le.2 j.1.2), Set.image_empty,
      Submodule.span_empty]
  sub_succ_le r i := by
    obtain ⟨b, hb⟩ := hF i
    rw [hb, hb]
    exact Submodule.span_mono (Set.image_mono fun j hj => Nat.le_of_succ_le hj)
  nonempty_quotient r i := by
    obtain ⟨b, hb⟩ := hF i
    rw [hb, hb]
    exact nonempty_quotient_span_blocks b r

/-- After a change of rings the images of the steps span what the blocks of a basis span. -/
theorem exists_basis_map (φ : R →+* S) (V : PartialFlag R d ν) (i : I) :
    ∃ b : Module.Basis (Σ r : Fin m, Fin (ν r i)) S (Fin (d i) → S),
      ∀ r, Submodule.span S ((φ ∘ ·) '' (V.sub r i : Set (Fin (d i) → R))) =
        Submodule.span S (b '' {j | r.1 ≤ j.1.1}) := by
  obtain ⟨b, hb⟩ := V.exists_basis i
  obtain ⟨b', hb'⟩ := exists_basis_comp φ b
  exact ⟨b', fun r => by simp only [hb, span_comp_image_span, Set.image_image, hb']⟩

/-- The flag that arises from a flag by a change of rings: its steps are spanned by the images of
the steps. -/
def map (φ : R →+* S) (V : PartialFlag R d ν) : PartialFlag S d ν :=
  ofBasis (fun r i => Submodule.span S ((φ ∘ ·) '' (V.sub r i : Set (Fin (d i) → R))))
    (V.exists_basis_map φ)

/-- A flag stays the same under the identity of its ring. -/
theorem map_id (V : PartialFlag R d ν) : V.map (.id R) = V := by
  ext r i : 3
  exact (congrArg _ (Set.image_id _)).trans (Submodule.span_eq _)

/-- Two changes of rings in a row are the change along the composition. -/
theorem map_map (ψ : S →+* S') (φ : R →+* S) (V : PartialFlag R d ν) :
    (V.map φ).map ψ = V.map (ψ.comp φ) := by
  ext r i : 3
  refine (span_comp_image_span ψ _).trans ?_
  rw [Set.image_image]
  rfl

end PartialFlag

variable {I Ω : Type u} (out inn : Ω → I) (k : Type u) [Field k]

/-- The space of representations of an oriented graph on the graded vector space with parts
`k ^ d i`, that is the sum over all arrows `h` of the spaces of linear maps from the part at `out h`
to the part at `inn h`. As a scheme it is the affine space whose coordinates are the entries of the
matrices.

See more: kashiwara-saito-geometric-crystal p.9 -/
noncomputable abbrev repSpace (d : I → ℕ) : Scheme.{u} :=
  𝔸(Σ h : Ω, Fin (d (inn h)) × Fin (d (out h)); Spec (.of k))

variable {out inn k} {d : I → ℕ} {T T' : Scheme.{u}}

/-- The matrix of the arrow `h` in the family of representations `x` over `T`. -/
noncomputable def pointMatrix (x : T ⟶ repSpace out inn k d) (h : Ω) :
    Matrix (Fin (d (inn h))) (Fin (d (out h))) Γ(T, ⊤) :=
  .of fun a b => x.appTop (AffineSpace.coord _ ⟨h, a, b⟩)

/-- The matrices of the inverse image of a family of representations are the inverse images of its
matrices. -/
theorem pointMatrix_comp (f : T' ⟶ T) (x : T ⟶ repSpace out inn k d) (h : Ω) :
    pointMatrix (f ≫ x) h = (pointMatrix x h).map f.appTop := by
  ext a b
  exact congrArg (fun φ => φ.hom (AffineSpace.coord _ ⟨h, a, b⟩)) (Scheme.Hom.comp_appTop f x)

/-- The matrices of a family of representations at a point of `T'` are those at its image in `T`. -/
theorem map_pointMatrix_stalkMap (f : T' ⟶ T) (x : T ⟶ repSpace out inn k d) (h : Ω) (t : T') :
    ((pointMatrix x h).map (T.presheaf.germ ⊤ (f t) trivial)).map (f.stalkMap t) =
      (pointMatrix (f ≫ x) h).map (T'.presheaf.germ ⊤ t trivial) := by
  rw [pointMatrix_comp]
  ext a b
  exact Scheme.Hom.germ_stalkMap_apply f ⊤ t trivial _

variable (out inn k d) {m : ℕ} (ν : Fin m → I → ℕ)

/-- A family over the scheme `T` of pairs of a representation of an oriented graph, on the graded
vector space with parts `k ^ d i`, and a flag of type `ν` that it stabilises. The flag is given at
every point of `T`, over the local ring there; near every point it comes from a flag over the ring
of functions. The matrices of the representation map every step of the flag into itself.

See more: kashiwara-saito-geometric-crystal p.16 -/
@[ext]
structure StableFlag (T : Scheme.{u}) where
  /-- The representation. -/
  rep : T ⟶ repSpace out inn k d
  /-- The flag at the point `t`. -/
  flag (t : T) : PartialFlag (T.presheaf.stalk t) d ν
  exists_map_eq (t : T) : ∃ (U : T.Opens) (_ : t ∈ U) (V : PartialFlag Γ(T, U) d ν),
    ∀ (s : T) (hs : s ∈ U), V.map (T.presheaf.germ U s hs).hom = flag s
  stable (t : T) (r : Fin (m + 1)) (h : Ω) : ∀ v ∈ (flag t).sub r (out h),
    ((pointMatrix rep h).map (T.presheaf.germ ⊤ t trivial)).mulVec v ∈ (flag t).sub r (inn h)

namespace StableFlag

variable {out inn k d ν} {T'' : Scheme.{u}}

/-- The inverse image of a family along a morphism of schemes. -/
@[simps]
noncomputable def pullback (f : T' ⟶ T) (V : StableFlag out inn k d ν T) :
    StableFlag out inn k d ν T' where
  rep := f ≫ V.rep
  flag t := (V.flag (f t)).map (f.stalkMap t).hom
  exists_map_eq t := by
    obtain ⟨U, hU, W, hW⟩ := V.exists_map_eq (f t)
    refine ⟨f ⁻¹ᵁ U, hU, W.map (f.app U).hom, fun s hs => (W.map_map _ _).trans ?_⟩
    have e : (T'.presheaf.germ (f ⁻¹ᵁ U) s hs).hom.comp (f.app U).hom =
        (f.stalkMap s).hom.comp (T.presheaf.germ U (f s) hs).hom :=
      congrArg CommRingCat.Hom.hom (Scheme.Hom.germ_stalkMap f U s hs).symm
    rw [e, ← PartialFlag.map_map, hW (f s) hs]
  stable t r h _ hv := by
    rw [← map_pointMatrix_stalkMap]
    exact mulVec_mem_span_comp_image (f.stalkMap t).hom (V.stable (f t) r h) hv

/-- The inverse image of a family along the identity is the family itself. -/
theorem pullback_id (V : StableFlag out inn k d ν T) : V.pullback (𝟙 T) = V := by
  refine StableFlag.ext (Category.id_comp _) (funext fun t => ?_)
  simp only [pullback, Scheme.Hom.stalkMap_id]
  exact (V.flag t).map_id

/-- The inverse image along a composition is the inverse image in two steps. -/
theorem pullback_comp (g : T'' ⟶ T') (f : T' ⟶ T) (V : StableFlag out inn k d ν T) :
    V.pullback (g ≫ f) = (V.pullback f).pullback g := by
  refine StableFlag.ext (Category.assoc _ _ _) (funext fun t => ?_)
  simp only [pullback, Scheme.Hom.stalkMap_comp]
  exact ((V.flag _).map_map _ _).symm

end StableFlag

/-- The functor of the families of pairs of a representation on the graded vector space with parts
`k ^ d i` and a flag of type `ν` that it stabilises. -/
noncomputable def stableFlagFunctor : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj T := StableFlag out inn k d ν T.unop
  map f := ↾fun V => V.pullback f.unop
  map_id _ := ConcreteCategory.hom_ext _ _ fun V => V.pullback_id
  map_comp f g := ConcreteCategory.hom_ext _ _ fun V => V.pullback_comp g.unop f.unop

end ComparisonTheorems.GeometricCanonicalBasis
