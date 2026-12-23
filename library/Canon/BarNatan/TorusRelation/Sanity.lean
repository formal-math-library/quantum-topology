import Canon.BarNatan.TorusRelation
import Canon.BarNatan.Cob3.Sanity
import Canon.Lemmas.BarNatan.FreeSpan

/-!
# Tests for the relation `T`

The relation `T` trades a closed torus for a factor of two: a cobordism with one more torus is
related to twice the cobordism, a cobordism with a closed torus is related to twice the
cobordism without it, the torus itself is related to twice the empty cobordism and two tori to
four times.  The sum of the coefficients of a formal combination, each weighted by two to the
number of closed tori of its cobordism, is the same for related combinations; hence no cobordism
is related to zero, the torus is related to no other multiple of the empty cobordism than
twice, the empty cobordism is not related to twice the torus, and a surface of genus two or a
sphere is not related to twice the empty cobordism.  The relation is an equivalence relation
compatible with sums and with composition on both sides, it is contained in the local relations
that define `Cob3l k`, where related combinations become equal, and Khovanov's matrices do not
tell related combinations apart.
-/

namespace BarNatan

namespace TorusRelationSanity

open CategoryTheory Cob3Sanity

variable {k : ℕ} {O O' P P' : Smoothing k}

/-- The relation `T` sets a cobordism with one more closed torus equal to twice the
cobordism. -/
theorem torusRel_addClosed (C : Cobordism O O') :
    torusRel (Cob3.freeMk (C.addClosed 1)) (2 • Cob3.freeMk C) := by
  unfold torusRel
  rw [two_nsmul]
  exact AddSubgroup.subset_closure ⟨C, rfl⟩

/-- The cobordism obtained from `C` by removing one closed torus, if it has one. -/
def removeTorus (C : Cobordism O O') : Cobordism O O' :=
  { C with closed := C.closed.erase 1 }

/-- A cobordism that has a closed torus among its components is related to twice the cobordism
obtained by removing that torus. -/
theorem torusRel_removeTorus (C : Cobordism O O') (h : 1 ∈ C.closed) :
    torusRel (Cob3.freeMk C) (2 • Cob3.freeMk (removeTorus C)) := by
  have h1 : (removeTorus C).addClosed 1 = C :=
    Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (Multiset.cons_erase h)
  have h2 := torusRel_addClosed (removeTorus C)
  rwa [h1] at h2

/-- The relation `T` is an equivalence relation. -/
theorem torusRel_equivalence : Equivalence (torusRel (O := O) (O' := O')) where
  refl f := by
    unfold torusRel
    rw [sub_self]
    exact zero_mem _
  symm h := by
    have h1 := neg_mem h
    rwa [neg_sub] at h1
  trans h h' := by
    have h1 := add_mem h h'
    rwa [sub_add_sub_cancel] at h1

/-- The relation `T` is compatible with sums. -/
theorem torusRel_add {f₁ f₂ g₁ g₂ : Cob3.freeOf O ⟶ Cob3.freeOf O'} (hf : torusRel f₁ f₂)
    (hg : torusRel g₁ g₂) : torusRel (f₁ + g₁) (f₂ + g₂) := by
  have h := add_mem hf hg
  rwa [sub_add_sub_comm] at h

/-- A closed torus of a cobordism is a closed torus of the cobordism with a cobordism placed
below and a cobordism placed atop. -/
theorem comp_addClosed_comp (A : Cobordism P O) (C : Cobordism O O') (B : Cobordism O' P')
    (g : ℕ) : A.comp ((C.addClosed g).comp B) = (A.comp (C.comp B)).addClosed g :=
  Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (by
    change A.closed + (g ::ₘ C.closed + B.closed + _) + _ =
      g ::ₘ (A.closed + (C.closed + B.closed + _) + _)
    rw [Multiset.cons_add, Multiset.cons_add, Multiset.add_cons, Multiset.cons_add]
    rfl)

/-- The relation `T` is local: it is compatible with composition on both sides. -/
theorem torusRel_comp (a : Cob3.freeOf P ⟶ Cob3.freeOf O) (b : Cob3.freeOf O' ⟶ Cob3.freeOf P')
    {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'} (h : torusRel f g) :
    torusRel (a ≫ f ≫ b) (a ≫ g ≫ b) := by
  unfold torusRel at h ⊢
  rw [← Preadditive.comp_sub, ← Preadditive.sub_comp]
  refine Cob3.comp_mem_closure ?_ a b h
  rintro A B y ⟨C, rfl⟩
  have hc : ∀ D : Cobordism O O', Cob3.freeMk A ≫ Cob3.freeMk D ≫ Cob3.freeMk B =
      Cob3.freeMk (A.comp (D.comp B)) := fun D =>
    (congrArg (Cob3.freeMk A ≫ ·) ((Free.embedding ℤ (Cob3 k)).map_comp _ _).symm).trans
      ((Free.embedding ℤ (Cob3 k)).map_comp _ _).symm
  refine AddSubgroup.subset_closure ⟨A.comp (C.comp B), ?_⟩
  rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.add_comp, Preadditive.comp_add,
    hc, hc, comp_addClosed_comp]

/-- The relation `T` is one of the local relations by which `Cob3l k` is the quotient. -/
theorem localRel_of_torusRel {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'} (h : torusRel f g) :
    localRel k f g := by
  refine AddSubgroup.closure_mono ?_ h
  rintro x ⟨C, rfl⟩
  refine ⟨O, O', 𝟙 _, _, 𝟙 _, Or.inr (Or.inl ⟨C, rfl⟩), ?_⟩
  rw [Category.comp_id, Category.id_comp]

/-- Formal combinations related by `T` become equal in `Cob3l k`. -/
theorem quotient_map_eq_of_torusRel {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (h : torusRel f g) : (Cob3l.quotient k).map f = (Cob3l.quotient k).map g :=
  CategoryTheory.Quotient.sound (localRel k) (localRel_of_torusRel h)

/-- Khovanov's topological field theory satisfies the relation `T`: formal combinations related
by `T` have the same matrix. -/
theorem khovanov_eq_of_torusRel {O O' : Smoothing 0} {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (h : torusRel f g) : khovanov O O' f = khovanov O O' g :=
  khovanov_eq_of_localRel f g (localRel_of_torusRel h)

/-- The weight of a cobordism: two to the number of its closed tori. -/
def torusWeight (C : Cobordism O O') : ℤ := 2 ^ C.closed.count 1

/-- Related combinations have the same sum of coefficients weighted by two to the number of
closed tori. -/
theorem weightSum_eq_of_torusRel {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'} (h : torusRel f g) :
    Cob3.weightSum torusWeight f = Cob3.weightSum torusWeight g := by
  rw [← sub_eq_zero, ← map_sub]
  refine Cob3.weightSum_eq_zero_of_mem_closure torusWeight ?_ h
  rintro y ⟨C, rfl⟩
  rw [map_sub, map_add, Cob3.weightSum_freeMk, Cob3.weightSum_freeMk]
  change (2 : ℤ) ^ (1 ::ₘ C.closed).count 1 - (2 ^ C.closed.count 1 + 2 ^ C.closed.count 1) = 0
  rw [Multiset.count_cons_self, pow_succ]
  ring

/-- The relation `T` sets no cobordism to zero; in particular the relation `S` does not follow
from it. -/
theorem not_torusRel_freeMk_zero (C : Cobordism O O') : ¬ torusRel (Cob3.freeMk C) 0 := by
  intro h
  have h1 := weightSum_eq_of_torusRel h
  rw [Cob3.weightSum_freeMk, map_zero] at h1
  exact pow_ne_zero _ two_ne_zero h1

/-- The closed torus is related to twice the empty cobordism, and to no other multiple of
it. -/
theorem torusRel_torus_iff (n : ℤ) :
    torusRel (Cob3.freeMk (closedSurface 1)) (n • 𝟙 (Cob3.freeOf (loops 0))) ↔ n = 2 := by
  constructor
  · intro h
    have h1 := weightSum_eq_of_torusRel h
    rw [Cob3.weightSum_freeMk, map_zsmul] at h1
    have h2 : Cob3.weightSum torusWeight (𝟙 (Cob3.freeOf (loops 0))) = 1 :=
      Cob3.weightSum_freeMk torusWeight (Cobordism.id (loops 0))
    rw [h2, smul_eq_mul, mul_one] at h1
    exact h1.symm
  · rintro rfl
    exact torusRel_addClosed (Cobordism.id (loops 0))

/-- Two closed tori are related to four times the empty cobordism. -/
theorem torusRel_two_tori :
    torusRel (Cob3.freeMk ((closedSurface 1).addClosed 1)) (4 • 𝟙 (Cob3.freeOf (loops 0))) := by
  refine torusRel_equivalence.trans (torusRel_addClosed (closedSurface 1)) ?_
  have h := torusRel_add (torusRel_addClosed (Cobordism.id (loops 0)))
    (torusRel_addClosed (Cobordism.id (loops 0)))
  have h4 : (4 : ℕ) • 𝟙 (Cob3.freeOf (loops 0)) =
      2 • Cob3.freeMk (Cobordism.id (loops 0)) + 2 • Cob3.freeMk (Cobordism.id (loops 0)) := by
    rw [← add_nsmul]
    rfl
  rw [h4, two_nsmul (Cob3.freeMk (closedSurface 1))]
  exact h

/-- The empty cobordism is not related to twice the closed torus: the factor two stands on the
side from which the torus has been removed. -/
theorem not_torusRel_id_torus :
    ¬ torusRel (𝟙 (Cob3.freeOf (loops 0))) (2 • Cob3.freeMk (closedSurface 1)) := by
  intro h
  have h1 := weightSum_eq_of_torusRel h
  have h2 : Cob3.weightSum torusWeight (𝟙 (Cob3.freeOf (loops 0))) = 1 :=
    Cob3.weightSum_freeMk torusWeight (Cobordism.id (loops 0))
  rw [h2, map_nsmul, Cob3.weightSum_freeMk] at h1
  exact absurd h1 (by decide)

/-- A closed surface of genus two and a closed sphere are not related to twice the empty
cobordism: the relation is about closed components of genus one. -/
theorem not_torusRel_of_ne_one (g : ℕ) (hg : g ≠ 1) :
    ¬ torusRel (Cob3.freeMk (closedSurface g)) (2 • 𝟙 (Cob3.freeOf (loops 0))) := by
  intro h
  have h1 := weightSum_eq_of_torusRel h
  have h2 : Cob3.weightSum torusWeight (𝟙 (Cob3.freeOf (loops 0))) = 1 :=
    Cob3.weightSum_freeMk torusWeight (Cobordism.id (loops 0))
  rw [map_nsmul, h2, Cob3.weightSum_freeMk] at h1
  have h3 : torusWeight (closedSurface g) = 1 := by
    change (2 : ℤ) ^ (g ::ₘ (0 : Multiset ℕ)).count 1 = 1
    rw [Multiset.count_cons_of_ne (Ne.symm hg), Multiset.count_zero, pow_zero]
  rw [h3] at h1
  exact absurd h1 (by decide)

/-- Twice the closed surface of genus two, which vanishes in `Cob3l 0` by neck cutting, is not
related to zero by `T` alone. -/
theorem not_torusRel_genus_two : ¬ torusRel (2 • Cob3.freeMk (closedSurface 2)) 0 ∧
    (Cob3l.quotient 0).map (2 • Cob3.freeMk (closedSurface 2)) = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := weightSum_eq_of_torusRel h
    rw [map_nsmul, Cob3.weightSum_freeMk, map_zero] at h1
    exact absurd h1 (by decide)
  · rw [Functor.map_nsmul]
    exact two_nsmul_genus_two

end TorusRelationSanity

end BarNatan
