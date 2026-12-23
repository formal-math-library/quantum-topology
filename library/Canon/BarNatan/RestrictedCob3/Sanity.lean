/-
Tests for the restricted category of cobordisms of degree zero and its trace group.
-/
import Canon.BarNatan.RestrictedCob3
import Canon.BarNatan.Cob3.Sanity
import Canon.Topology.Knot.Khovanov.TraceGroup.Trace
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tests for `Cob³₀/l(k)` and the trace groups `Ξ_k`

The objects of `Cob3Zero k` are the smoothings with a degree shift, and a cobordism of degree
`m - m'` from `S` to `S'` gives a morphism from `S{m}` to `S'{m'}`; the identities and the
composites are those of the cobordisms.  The relations `S`, `T`, `4Tu` hold, necks can be cut, a cobordism with a
component of genus greater than `1` is zero, and `2` is invertible.  The category is not
collapsed: by Khovanov's topological field theory no nonzero integer multiple of the identity of
the empty smoothing with a shift is zero; and the shifts matter: there is no nonzero morphism
from `∅{0}` to `∅{1}`, and the disk bounded by a loop is a morphism from `∅{1}` to `○{0}`.

The trace group `Ξ_k` receives every endomorphism, satisfies the trace relation, is generated
by the endomorphisms, and is universal for the traces on `Cob3Zero k`.  The class of the identity
of `∅{m}` has infinite order in `Ξ_0`.
-/

namespace BarNatan

namespace RestrictedCob3Sanity

open CategoryTheory Cob3Sanity

universe w

variable {k : ℕ} {O O' : Smoothing k}

/-! ### Components of genus greater than `1` -/

/-- A closed surface has a component of genus greater than `1` exactly when its genus is
greater than `1`: the sphere and the torus do not, the surface of genus two does. -/
theorem hasHighGenus_closedSurface_iff (g : ℕ) : (closedSurface g).HasHighGenus ↔ 1 < g := by
  constructor
  · rintro (⟨x, -⟩ | ⟨g', hg', h⟩)
    · rcases x with i | l | l
      · exact i.elim0
      · exact l.elim0
      · exact l.elim0
    · rw [show (closedSurface g).closed = {g} from rfl, Multiset.mem_singleton] at hg'
      exact hg' ▸ h
  · exact fun h => Or.inr ⟨g, Multiset.mem_singleton_self g, h⟩

/-- A product cobordism has no component of genus greater than `1`. -/
theorem not_hasHighGenus_id (O : Smoothing k) : ¬ (Cobordism.id O).HasHighGenus := by
  rintro (⟨x, hx⟩ | ⟨g, hg, -⟩)
  · exact Nat.not_lt_zero 1 hx
  · exact absurd hg (Multiset.notMem_zero g)

/-- The connected surface of genus `g` bounded by two loops has a component of genus greater
than `1` exactly when `1 < g`. -/
theorem hasHighGenus_annulus_iff (g : ℕ) : (annulus g).HasHighGenus ↔ 1 < g := by
  constructor
  · rintro (⟨x, hx⟩ | ⟨g', hg', -⟩)
    · exact hx
    · exact absurd hg' (Multiset.notMem_zero g')
  · exact fun h => Or.inl ⟨Sum.inr (Sum.inr (0 : Fin 2)), h⟩

/-- The cylinder over a loop has no component of genus greater than `1`. -/
theorem not_hasHighGenus_id_loop : ¬ (Cobordism.id (loops 1)).HasHighGenus := by
  decide

/-- The disk bounded by a loop has no component of genus greater than `1`. -/
theorem not_hasHighGenus_cup : ¬ cup.HasHighGenus := by
  decide

/-- The surface of genus two bounded by two loops has a component of genus greater than `1`,
the surface of genus one bounded by them has none. -/
theorem hasHighGenus_annulus_two : (annulus 2).HasHighGenus ∧ ¬ (annulus 1).HasHighGenus := by
  decide

/-- The closed surface of genus two has a component of genus greater than `1`, the closed torus
has none. -/
theorem hasHighGenus_closedSurface_two :
    (closedSurface 2).HasHighGenus ∧ ¬ (closedSurface 1).HasHighGenus := by
  decide

/-! ### The relations of `Cob3Half` -/

/-- A formal combination of cobordisms listed in `restrictedGen` vanishes in `Cob3Half k`. -/
theorem map_eq_zero_of_mem_restrictedGen {x : Cob3.halfOf O ⟶ Cob3.halfOf O'}
    (hx : x ∈ restrictedGen O O') :
    (CategoryTheory.Quotient.functor (restrictedRel k)).map x = 0 := by
  have h : restrictedRel k x 0 := by
    refine AddSubgroup.subset_closure ⟨O, O', 𝟙 _, x, 𝟙 _, hx, ?_⟩
    rw [sub_zero, Category.comp_id, Category.id_comp]
  exact (CategoryTheory.Quotient.sound (restrictedRel k) h).trans
    ((CategoryTheory.Quotient.functor (restrictedRel k)).map_zero _ _)

/-- The functor from the formal integral combinations of cobordisms to `Cob3Half k`: change the
coefficients to `ℤ[1/2]`, then take the class. -/
noncomputable def fromFree (k : ℕ) : Free ℤ (Cob3 k) ⥤ Cob3Half k :=
  Cob3.changeCoeff ZInvTwo k ⋙ CategoryTheory.Quotient.functor (restrictedRel k)

instance fromFree_additive (k : ℕ) : (fromFree k).Additive :=
  inferInstanceAs
    (Cob3.changeCoeff ZInvTwo k ⋙ CategoryTheory.Quotient.functor (restrictedRel k)).Additive

/-- The functor from the formal integral combinations sends a cobordism to its class. -/
theorem fromFree_map_freeMk (C : Cobordism O O') :
    (fromFree k).map (Cob3.freeMk C) = Cob3Half.homMk C :=
  congrArg (CategoryTheory.Quotient.functor (restrictedRel k)).map (Cob3.changeCoeff_map_freeMk C)

/-- The integral combinations of cobordisms that the local relations `S`, `T` and `4Tu` set to
zero vanish in `Cob3Half k`. -/
theorem fromFree_map_eq_zero_of_mem_localGen {y : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (hy : y ∈ localGen O O') : (fromFree k).map y = 0 :=
  map_eq_zero_of_mem_restrictedGen (Or.inl ⟨y, hy, rfl⟩)

/-- The relation `S`: a cobordism with a closed sphere is zero. -/
theorem homMk_eq_zero_of_sphere (C : Cobordism O O') (h : 0 ∈ C.closed) :
    Cob3Half.homMk C = 0 :=
  (fromFree_map_freeMk C).symm.trans (fromFree_map_eq_zero_of_mem_localGen (Or.inl ⟨C, h, rfl⟩))

/-- The relation `T`: a closed torus may be traded for a factor of two. -/
theorem homMk_addClosed_one (C : Cobordism O O') :
    Cob3Half.homMk (C.addClosed 1) = Cob3Half.homMk C + Cob3Half.homMk C := by
  have h := fromFree_map_eq_zero_of_mem_localGen (k := k) (O := O) (O' := O')
    (Or.inr (Or.inl ⟨C, rfl⟩))
  rw [Functor.map_sub, Functor.map_add, sub_eq_zero, fromFree_map_freeMk,
    fromFree_map_freeMk] at h
  exact h

/-- The relation `4Tu`: for a cobordism `D` with four further loops in its bottom boundary,
joining the loops `0`, `1` or the loops `2`, `3` by a tube and capping the other two by disks
gives, in total, the same as joining the loops `0`, `2` or the loops `1`, `3`. -/
theorem homMk_fourTu (D : Cobordism (O.addLoops 4) O') :
    Cob3Half.homMk ((Cobordism.tube O 0 1).comp D) +
        Cob3Half.homMk ((Cobordism.tube O 2 3).comp D) =
      Cob3Half.homMk ((Cobordism.tube O 0 2).comp D) +
        Cob3Half.homMk ((Cobordism.tube O 1 3).comp D) := by
  have h := fromFree_map_eq_zero_of_mem_localGen (k := k) (O := O) (O' := O')
    (Or.inr (Or.inr ⟨D, rfl⟩))
  simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    one_smul, neg_smul, Functor.map_add, Functor.map_neg, fromFree_map_freeMk] at h
  rw [← sub_eq_zero]
  refine Eq.trans ?_ h
  abel

/-- A cobordism with a component of genus greater than `1` is zero. -/
theorem homMk_eq_zero_of_hasHighGenus (C : Cobordism O O') (h : C.HasHighGenus) :
    Cob3Half.homMk C = 0 :=
  map_eq_zero_of_mem_restrictedGen (Or.inr ⟨C, h, rfl⟩)

/-- The closed surfaces of genus greater than `1` are zero. -/
theorem homMk_closedSurface_eq_zero {g : ℕ} (hg : 1 < g) :
    Cob3Half.homMk (closedSurface g) = 0 :=
  homMk_eq_zero_of_hasHighGenus _ ((hasHighGenus_closedSurface_iff g).2 hg)

/-- Combinations of cobordisms that the local relations of `Cob³/l` identify have the same class
in `Cob3Half k`. -/
theorem fromFree_map_eq_of_localRel {X Y : Free ℤ (Cob3 k)} (f g : X ⟶ Y)
    (h : localRel k f g) : (fromFree k).map f = (fromFree k).map g := by
  rw [← sub_eq_zero, ← Functor.map_sub]
  refine AddSubgroup.closure_induction (p := fun y _ => (fromFree k).map y = 0) ?_ ?_ ?_ ?_ h
  · rintro y ⟨P, P', a, x, b, hx, rfl⟩
    rw [Functor.map_comp, Functor.map_comp, fromFree_map_eq_zero_of_mem_localGen hx,
      Limits.zero_comp, Limits.comp_zero]
  · exact Functor.map_zero _ _ _
  · intro y z _ _ hy hz
    rw [Functor.map_add, hy, hz, add_zero]
  · intro y _ hy
    rw [Functor.map_neg, hy, neg_zero]

/-- The category `Cob3Half k` receives `Cob³/l`: the functor from the formal integral
combinations of cobordisms factors through the quotient functor onto `Cob3l k`, so that the
classes of cobordisms are composed in `Cob3Half k` as they are in `Cob³/l`. -/
theorem exists_functor_cob3l :
    ∃ F : Cob3l k ⥤ Cob3Half k, Cob3l.quotient k ⋙ F = fromFree k :=
  ⟨CategoryTheory.Quotient.lift (localRel k) (fromFree k) fun _ _ f g h =>
      fromFree_map_eq_of_localRel f g h,
    CategoryTheory.Quotient.lift_spec _ _ _⟩

/-! ### The relations do not collapse `Cob3Half 0` -/

/-- Khovanov's matrices vanish on the combinations of cobordisms listed in `restrictedGen`. -/
theorem khovanovMatrixOver_eq_zero_of_mem_restrictedGen {P P' : Smoothing 0}
    {x : Cob3.halfOf P ⟶ Cob3.halfOf P'} (hx : x ∈ restrictedGen P P') :
    Cob3.khovanovMatrixOver ZInvTwo P P' x = 0 := by
  rcases hx with ⟨y, hy, rfl⟩ | ⟨C, hC, rfl⟩
  · exact Cob3.khovanovMatrixOver_eq_zero_of_mem_localGen hy
  · exact Cob3.khovanovMatrixOver_eq_zero_of_genus C hC

/-- Related combinations of cobordisms have the same matrix. -/
theorem khovanovMatrixOver_eq_of_restrictedRel (P P' : Smoothing 0)
    (f g : Cob3.halfOf P ⟶ Cob3.halfOf P') (h : restrictedRel 0 f g) :
    Cob3.khovanovMatrixOver ZInvTwo P P' f = Cob3.khovanovMatrixOver ZInvTwo P P' g :=
  Cob3.khovanovMatrixOver_eq_of_sub_mem_closure (fun P P' => restrictedGen P P')
    (fun _ _ _ hx => khovanovMatrixOver_eq_zero_of_mem_restrictedGen hx) f g h

/-- The matrix of Khovanov's topological field theory on a morphism of `Cob3Half 0`. -/
noncomputable def khovanov (P P' : Smoothing 0) :
    (Cob3Half.of P ⟶ Cob3Half.of P') →+ Matrix (Finset P.Loop) (Finset P'.Loop) ZInvTwo :=
  AddMonoidHom.mk' (Cob3.khovanovMatrixQuot (restrictedRel 0) P P')
    (Cob3.khovanovMatrixQuot_add khovanovMatrixOver_eq_of_restrictedRel)

/-- The matrix of the class of a cobordism has Khovanov's entries. -/
theorem khovanov_homMk {P P' : Smoothing 0} (C : Cobordism P P') (S : Finset P.Loop)
    (S' : Finset P'.Loop) :
    khovanov P P' (Cob3Half.homMk C) S S' = (Cobordism.khovanovEntry C S S' : ZInvTwo) :=
  (congrFun (congrFun (Cob3.khovanovMatrixQuot_map khovanovMatrixOver_eq_of_restrictedRel
    (Cob3.halfMk C)) S) S').trans (Cob3.khovanovMatrixOver_map C S S')

/-- The matrix of an identity is the identity matrix. -/
theorem khovanov_id (P : Smoothing 0) : khovanov P P (𝟙 (Cob3Half.of P)) = 1 :=
  Cob3.khovanovMatrixQuot_id khovanovMatrixOver_eq_of_restrictedRel P

/-- The matrices are functorial. -/
theorem khovanov_comp {P P' P'' : Smoothing 0} (f : Cob3Half.of P ⟶ Cob3Half.of P')
    (g : Cob3Half.of P' ⟶ Cob3Half.of P'') :
    khovanov P P'' (f ≫ g) = khovanov P P' f * khovanov P' P'' g :=
  Cob3.khovanovMatrixQuot_comp khovanovMatrixOver_eq_of_restrictedRel f g

/-- No nonzero integer multiple of the identity of a smoothing without boundary points is zero
in `Cob3Half 0`: the relations do not collapse the category. -/
theorem zsmul_id_eq_zero_iff (P : Smoothing 0) (n : ℤ) :
    n • 𝟙 (Cob3Half.of P) = 0 ↔ n = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have h1 := congrArg (khovanov P P) h
  rw [map_zsmul, khovanov_id, map_zero] at h1
  have h2 := congrFun (congrFun h1 ∅) ∅
  rw [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, zsmul_eq_mul, mul_one] at h2
  exact Cob3.intCast_injective_away_two (h2.trans Int.cast_zero.symm)

/-- The closed torus is twice the identity of the empty smoothing, and it is not zero. -/
theorem homMk_torus :
    Cob3Half.homMk (closedSurface 1) = 2 • 𝟙 (Cob3Half.of (loops 0)) ∧
      Cob3Half.homMk (closedSurface 1) ≠ 0 := by
  have h : Cob3Half.homMk (closedSurface 1) = 2 • 𝟙 (Cob3Half.of (loops 0)) := by
    rw [← Cob3Half.homMk_id, two_nsmul]
    exact homMk_addClosed_one _
  refine ⟨h, fun h0 => ?_⟩
  exact absurd ((zsmul_id_eq_zero_iff (loops 0) 2).1
    ((ofNat_zsmul _ 2).trans (h.symm.trans h0))) (by decide)

/-- The number `2` is invertible in `Cob3Half k`: every identity is twice a morphism. -/
theorem exists_add_self_eq_id (O : Smoothing k) :
    ∃ h : Cob3Half.of O ⟶ Cob3Half.of O, h + h = 𝟙 (Cob3Half.of O) := by
  obtain ⟨c, hc⟩ := Cob3.exists_two_mul_eq_one_away_two
  refine ⟨c • 𝟙 (Cob3Half.of O), ?_⟩
  rw [← add_smul, hc, one_smul]

/-! ### The category `Cob3Zero k` -/

/-- `Cob³₀/l(k)` is the category of the smoothings with a degree shift. -/
theorem cob3Zero_eq : Cob3Zero k = Cat.of (RestrictedSmoothing k) :=
  rfl

/-- The object `S{m}` of `Cob3Zero k`. -/
def obj (S : Smoothing k) (m : ℤ) : Cob3Zero k :=
  RestrictedSmoothing.mk S m

/-- The objects of `Cob3Zero k` are the pairs `S{m}` of a smoothing and an integer. -/
theorem obj_bijective : Function.Bijective fun p : Smoothing k × ℤ => obj p.1 p.2 :=
  ⟨fun _ _ h => h, fun X => ⟨X, rfl⟩⟩

/-- A product cobordism has degree `0`. -/
theorem deg_id (O : Smoothing k) : (Cobordism.id O).deg = 0 :=
  (Cobordism.degree_eq_sub _).symm.trans (Cobordism.degree_id O)

/-- The degree is additive under composition. -/
theorem deg_comp {O'' : Smoothing k} (C : Cobordism O O') (C' : Cobordism O' O'') :
    (C.comp C').deg = C.deg + C'.deg := by
  have h1 : (C.comp C').deg = (C.comp C').degree := (Cobordism.degree_eq_sub _).symm
  have h2 : C.deg = C.degree := (Cobordism.degree_eq_sub _).symm
  have h3 : C'.deg = C'.degree := (Cobordism.degree_eq_sub _).symm
  rw [h1, Cobordism.degree_comp, h2, h3]

/-- A cobordism of degree `m - m'` from `S` to `S'` is a morphism from `S{m}` to `S'{m'}` of
`Cob3Zero k`. -/
noncomputable def ofCob (C : Cobordism O O') (m m' : ℤ) (h : C.deg = m - m') :
    obj O m ⟶ obj O' m' :=
  ⟨Cob3Half.homMk C, Submodule.subset_span ⟨C, h, rfl⟩⟩

/-- Forgetting the shifts, the object `S{m}` is the smoothing `S`. -/
theorem forget_obj (S : Smoothing k) (m : ℤ) :
    (Cob3Zero.forget k).obj (obj S m) = Cob3Half.of S :=
  rfl

/-- Forgetting the shifts, the morphism of a cobordism is its class. -/
theorem forget_map_ofCob (C : Cobordism O O') (m m' : ℤ) (h : C.deg = m - m') :
    (Cob3Zero.forget k).map (ofCob C m m' h) = Cob3Half.homMk C :=
  rfl

/-- Two morphisms of `Cob3Zero k` with the same underlying combination of cobordisms are
equal. -/
theorem forget_map_injective {X Y : Cob3Zero k} :
    Function.Injective ((Cob3Zero.forget k).map : (X ⟶ Y) → _) :=
  fun _ _ h => Subtype.ext h

/-- The identity of `S{m}` is the class of the product cobordism of `S`. -/
theorem ofCob_id (O : Smoothing k) (m : ℤ) :
    ofCob (Cobordism.id O) m m ((deg_id O).trans (sub_self m).symm) =
      𝟙 (obj O m) :=
  Subtype.ext (Cob3Half.homMk_id O)

/-- Morphisms are composed by placing cobordisms atop each other. -/
theorem ofCob_comp {O'' : Smoothing k} (C : Cobordism O O') (C' : Cobordism O' O'')
    (m m' m'' : ℤ) (h : C.deg = m - m') (h' : C'.deg = m' - m'') :
    ofCob C m m' h ≫ ofCob C' m' m'' h' =
      ofCob (C.comp C') m m'' ((deg_comp C C').trans (by rw [h, h']; ring)) :=
  Subtype.ext (Cob3Half.homMk_comp C C')

/-- The relation `S` in `Cob3Zero k`: a cobordism with a closed sphere is zero. -/
theorem ofCob_eq_zero_of_sphere (C : Cobordism O O') (m m' : ℤ) (h : C.deg = m - m')
    (h0 : 0 ∈ C.closed) : ofCob C m m' h = 0 :=
  Subtype.ext (homMk_eq_zero_of_sphere C h0)

/-- In `Cob3Zero k` a cobordism with a component of genus greater than `1` is zero. -/
theorem ofCob_eq_zero_of_hasHighGenus (C : Cobordism O O') (m m' : ℤ) (h : C.deg = m - m')
    (hC : C.HasHighGenus) : ofCob C m m' h = 0 :=
  Subtype.ext (homMk_eq_zero_of_hasHighGenus C hC)

/-- The closed surface of genus two is a morphism from `∅{0}` to `∅{2}`, and it is zero. -/
theorem ofCob_genus_two : ofCob (closedSurface 2) 0 2 (by decide) = 0 :=
  ofCob_eq_zero_of_hasHighGenus _ _ _ _ ((hasHighGenus_closedSurface_iff 2).2 (by decide))

/-- The closed surface of genus three is a morphism from `∅{0}` to `∅{4}`, and it is zero. -/
theorem ofCob_genus_three : ofCob (closedSurface 3) 0 4 (by decide) = 0 :=
  ofCob_eq_zero_of_hasHighGenus _ _ _ _ ((hasHighGenus_closedSurface_iff 3).2 (by decide))

/-- The relation `T` in `Cob3Zero 0`: the closed torus is an endomorphism of `∅{m}`, twice the
identity. -/
theorem ofCob_torus (m : ℤ) :
    ofCob (closedSurface 1) m m ((by decide : (closedSurface 1).deg = 0).trans
      (sub_self m).symm) =
      𝟙 (obj (loops 0) m) + 𝟙 (obj (loops 0) m) :=
  Subtype.ext (homMk_torus.1.trans (two_nsmul _))

/-- The relation `4Tu` in `Cob3Zero k`: for a cobordism `D` with four further loops in its bottom
boundary, joining the loops `0`, `1` or the loops `2`, `3` by a tube and capping the other two
gives, in total, the same as joining the loops `0`, `2` or the loops `1`, `3`. -/
theorem ofCob_fourTu (D : Cobordism (O.addLoops 4) O') (m m' : ℤ)
    (h₁ : ((Cobordism.tube O 0 1).comp D).deg = m - m')
    (h₂ : ((Cobordism.tube O 2 3).comp D).deg = m - m')
    (h₃ : ((Cobordism.tube O 0 2).comp D).deg = m - m')
    (h₄ : ((Cobordism.tube O 1 3).comp D).deg = m - m') :
    ofCob _ m m' h₁ + ofCob _ m m' h₂ = ofCob _ m m' h₃ + ofCob _ m m' h₄ :=
  Subtype.ext (homMk_fourTu D)

/-- **Neck cutting** in `Cob3Zero 0`, a consequence of `4Tu`: from `∅{m}` to two loops with the
same shift, twice the tube is the sum of the two ways of cutting it into two disks and adding a
handle to one of them. -/
theorem ofCob_neck_cutting (m : ℤ) :
    ofCob (annulus 0) m m ((by decide : (annulus 0).deg = 0).trans (sub_self m).symm) +
        ofCob (annulus 0) m m ((by decide : (annulus 0).deg = 0).trans (sub_self m).symm) =
      ofCob (twoDisks 1 0) m m ((by decide : (twoDisks 1 0).deg = 0).trans (sub_self m).symm) +
        ofCob (twoDisks 0 1) m m
          ((by decide : (twoDisks 0 1).deg = 0).trans (sub_self m).symm) := by
  refine Subtype.ext ?_
  have h := homMk_fourTu (O := loops 0) (twoPants 0)
  rw [(by decide : (Cobordism.tube (loops 0) 0 1).comp (twoPants 0) = twoDisks 1 0),
    (by decide : (Cobordism.tube (loops 0) 2 3).comp (twoPants 0) = twoDisks 0 1),
    (by decide : (Cobordism.tube (loops 0) 0 2).comp (twoPants 0) = annulus 0),
    (by decide : (Cobordism.tube (loops 0) 1 3).comp (twoPants 0) = annulus 0)] at h
  exact h.symm

/-- No nonzero integer multiple of the identity of `∅{m}` is zero in `Cob3Zero 0`. -/
theorem zsmul_id_eq_zero_iff' (m n : ℤ) :
    n • 𝟙 (obj (loops 0) m) = 0 ↔ n = 0 := by
  refine ⟨fun h => (zsmul_id_eq_zero_iff (loops 0) n).1 ?_, fun h => by rw [h, zero_smul]⟩
  exact congrArg Subtype.val h

/-- The number `2` is invertible in `Cob3Zero k`: every identity is twice a morphism. -/
theorem exists_add_self_eq_id' (X : Cob3Zero k) : ∃ h : X ⟶ X, h + h = 𝟙 X := by
  obtain ⟨c, hc⟩ := Cob3.exists_two_mul_eq_one_away_two
  refine ⟨⟨c • 𝟙 (Cob3Half.of X.smoothing), Submodule.smul_mem _ c ?_⟩, Subtype.ext ?_⟩
  · have h := Cob3Half.id_mem_homogeneous X.smoothing
    rwa [← sub_self X.shift] at h
  · change c • 𝟙 (Cob3Half.of X.smoothing) + c • 𝟙 (Cob3Half.of X.smoothing) = _
    rw [← add_smul, hc, one_smul]
    rfl

/-- The degree of a closed cobordism is even. -/
theorem even_deg (C : Cobordism (loops 0) (loops 0)) : Even C.deg := by
  have h0 : (Finset.univ : Finset (Port (loops 0) (loops 0))) = ∅ :=
    Finset.univ_eq_empty_iff.2 ⟨fun x => by
      rcases x with i | l | l
      · exact i.elim0
      · exact l.elim0
      · exact l.elim0⟩
  have h1 : C.deg = (C.closed.map fun g : ℕ => 2 - 2 * (g : ℤ)).sum := by
    unfold Cobordism.deg Cobordism.eulerChar
    rw [h0, Finset.image_empty, Finset.sum_empty]
    simp
  rw [h1]
  refine Multiset.induction_on C.closed ?_ fun g s hs => ?_
  · exact ⟨0, by simp⟩
  · rw [Multiset.map_cons, Multiset.sum_cons]
    exact Even.add ⟨1 - g, by ring⟩ hs

/-- The shifts matter: there is no nonzero morphism from `∅{0}` to `∅{1}` in `Cob3Zero 0`,
since no closed cobordism has degree `-1`. -/
theorem eq_zero_of_shift_one
    (f : obj (loops 0) 0 ⟶ obj (loops 0) 1) : f = 0 := by
  refine Subtype.ext ?_
  have h : Cob3Half.homogeneous (loops 0) (loops 0) ((0 : ℤ) - 1) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro x ⟨C, hC, -⟩
    obtain ⟨r, hr⟩ := even_deg C
    omega
  have hf : f.1 ∈ Cob3Half.homogeneous (loops 0) (loops 0) ((0 : ℤ) - 1) := f.2
  rw [h] at hf
  exact hf

/-- The disk bounded by a loop, of degree `1`, is a nonzero morphism from `∅{1}` to `○{0}` of
`Cob3Zero 0`. -/
theorem ofCob_cup_ne_zero : ofCob cup 1 0 (by decide) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f => khovanov (loops 0) (loops 1) f.1 ∅ ∅) h
  change khovanov (loops 0) (loops 1) (Cob3Half.homMk cup) ∅ ∅ =
    khovanov (loops 0) (loops 1) 0 ∅ ∅ at h1
  rw [khovanov_homMk, map_zero, Matrix.zero_apply,
    (by decide : Cobordism.khovanovEntry cup ∅ ∅ = 1)] at h1
  exact absurd (Cob3.intCast_injective_away_two (h1.trans Int.cast_zero.symm)) one_ne_zero

/-- The disk bounded by a loop is a morphism from `∅{1}` to `○{0}`, not from `∅{0}` to
`○{1}`: its degree is `1 - 0`. -/
theorem exists_forget_map_eq_homMk_cup :
    ∃ f : obj (loops 0) 1 ⟶ obj (loops 1) 0, (Cob3Zero.forget 0).map f = Cob3Half.homMk cup :=
  ⟨ofCob cup 1 0 (by decide), rfl⟩

/-! ### The trace groups `Ξ_k` -/

open CategoryTheory.Preadditive

/-- The trace relation holds in `Ξ_k`: `F ≫ G` and `G ≫ F` have the same class. -/
theorem of_comp_comm {X Y : Cob3Zero k} (f : X ⟶ Y) (g : Y ⟶ X) :
    traceGroup.of X (f ≫ g) = traceGroup.of Y (g ≫ f) :=
  QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.subset_closure ⟨X, Y, f, g, rfl⟩)

/-- `Ξ_k` is generated by the classes of the endomorphisms of the objects of `Cob3Zero k`. -/
theorem closure_of_eq_top :
    AddSubgroup.closure
      {z : traceGroup k | ∃ (X : Cob3Zero k) (f : X ⟶ X), z = traceGroup.of X f} = ⊤ := by
  let _ := Classical.decEq (Cob3Zero k)
  have key : ∀ y : DirectSum (Cob3Zero k) fun X => (X ⟶ X),
      (QuotientAddGroup.mk' (traceRelation k) y : traceGroup k) ∈ AddSubgroup.closure
        {z : traceGroup k | ∃ (X : Cob3Zero k) (f : X ⟶ X), z = traceGroup.of X f} := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of X f => exact AddSubgroup.subset_closure ⟨X, f, rfl⟩
    | add y y' hy hy' => exact add_mem hy hy'
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (traceRelation k) z
  exact key y

/-- `Ξ_k` is universal for the traces on `Cob3Zero k`: every trace with values in an abelian
group factors through it in exactly one way. -/
theorem existsUnique_lift {A : Type w} [AddCommGroup A] (τ : Trace (Cob3Zero k) A) :
    ∃! φ : traceGroup k →+ A,
      ∀ (X : Cob3Zero k) (f : X ⟶ X), φ (traceGroup.of X f) = τ.toFun X f := by
  let _ := Classical.decEq (Cob3Zero k)
  have hψ : traceRelation k ≤ (DirectSum.toAddMonoid τ.toFun).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro z ⟨X, Y, f, g, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, DirectSum.toAddMonoid_of,
      DirectSum.toAddMonoid_of, τ.comp_comm, sub_self]
  let ψ : traceGroup k →+ A := QuotientAddGroup.lift _ (DirectSum.toAddMonoid τ.toFun) hψ
  have hψ' : ∀ (X : Cob3Zero k) (f : X ⟶ X), ψ (traceGroup.of X f) = τ.toFun X f :=
    fun X f => DirectSum.toAddMonoid_of _ _ _
  refine ⟨ψ, hψ', fun φ hφ => DFunLike.ext _ _ fun z => ?_⟩
  have h : z ∈ AddSubgroup.closure
      {z : traceGroup k | ∃ (X : Cob3Zero k) (f : X ⟶ X), z = traceGroup.of X f} := by
    rw [closure_of_eq_top]
    exact AddSubgroup.mem_top z
  refine AddSubgroup.closure_induction (p := fun z _ => φ z = ψ z) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨X, f, rfl⟩
    exact (hφ X f).trans (hψ' X f).symm
  · rw [map_zero, map_zero]
  · intro a b _ _ ha hb
    rw [map_add, map_add, ha, hb]
  · intro a _ ha
    rw [map_neg, map_neg, ha]

/-- The trace on `Cob3Zero 0` given by the traces of Khovanov's matrices. -/
noncomputable def khovanovTrace : Trace (Cob3Zero 0) ZInvTwo where
  toFun X := (Matrix.traceAddMonoidHom (Finset X.smoothing.Loop) ZInvTwo).comp
    ((khovanov X.smoothing X.smoothing).comp (Submodule.subtype _).toAddMonoidHom)
  comp_comm f g := by
    change Matrix.trace (khovanov _ _ (f.1 ≫ g.1)) = Matrix.trace (khovanov _ _ (g.1 ≫ f.1))
    rw [khovanov_comp, khovanov_comp, Matrix.trace_mul_comm]

/-- The class of the identity of `∅{m}` has infinite order in `Ξ_0`: the trace group is not
collapsed. -/
theorem zsmul_of_id_eq_zero_iff (m n : ℤ) :
    n • traceGroup.of (obj (loops 0) m) (𝟙 (obj (loops 0) m)) = 0 ↔ n = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  obtain ⟨φ, hφ, -⟩ := existsUnique_lift khovanovTrace
  have h1 := congrArg φ h
  rw [map_zsmul, hφ, map_zero] at h1
  have h2 : khovanovTrace.toFun (obj (loops 0) m) (𝟙 (obj (loops 0) m)) = 1 := by
    change Matrix.trace (khovanov (loops 0) (loops 0) (𝟙 (Cob3Half.of (loops 0)))) = 1
    rw [khovanov_id, Matrix.trace_one,
      (by decide : Fintype.card (Finset (loops 0).Loop) = 1), Nat.cast_one]
  rw [h2, zsmul_eq_mul, mul_one] at h1
  exact Cob3.intCast_injective_away_two (h1.trans Int.cast_zero.symm)

end RestrictedCob3Sanity

end BarNatan
