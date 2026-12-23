import Canon.Lemmas.DerivedGeometry.MappingPrestack.LocalizationEdge
import Canon.Lemmas.DerivedGeometry.PerfectStacks.GluedAlgebras.HomologySquare

/-!
# Models of glued algebras

Maps of dg algebras that localise homology are compared with the model of the localisation.  Two
semifree algebras with maps to a third that localise homology at cycles whose classes there add up
to one are both localisations of a semifree algebra.

## Main results

* `CommDGAlgCat.IsHomologyLocalization.bijective_comparison`: two localisations of homology at
  one cycle agree.
* `DerivedGeometry.Localisation.exists_lift`: maps inverting a cycle extend to its localisation.
* `DerivedGeometry.exists_gluedModel`: the glued algebra.
-/

universe u

open CategoryTheory DirectSum

noncomputable section

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B C E : CommDGAlgCat.{u} k} {q : ℤ}

/-- Classes of degree zero agree exactly when the cycles differ by a boundary. -/
theorem zeroCycleClass_eq_iff {a b : zeroCycles A} :
    zeroCycleClass A a = zeroCycleClass A b ↔ (a - b).1 ∈ homogeneousBoundaries A 0 := by
  rw [← sub_eq_zero, ← map_sub, Subtype.ext_iff]
  exact homologyClass_eq_zero_iff (homogeneousOfZero (a - b))

/-- A cycle times cycles of degree zero with one class changes by a boundary. -/
theorem mul_sub_mul_mem_boundaries {y : A.obj.carrier} (hy : y ∈ homogeneousCycles A q)
    {a b : zeroCycles A} (h : zeroCycleClass A a = zeroCycleClass A b) :
    y * a.1 - y * b.1 ∈ homogeneousBoundaries A q := by
  obtain ⟨w, hw, hdw⟩ := zeroCycleClass_eq_iff.1 h
  refine ⟨w * y, by simpa [add_comm] using SetLike.mul_mem_graded hw hy.1, ?_⟩
  rw [A.obj.d_mul y hw, (mem_homogeneousCycles.1 hy).2, mul_zero, smul_zero, add_zero, hdw,
    ← mul_sub]
  refine Eq.trans ?_ (show (a - b).1 * y = y * (a.1 - b.1) from by
    simpa using A.property (a - b).2.1 hy.1)
  rfl

/-- A cycle whose product with a cycle of invertible class bounds, bounds. -/
theorem mem_boundaries_of_isUnit_mul {y : A.obj.carrier} (hy : y ∈ homogeneousCycles A q)
    {a : zeroCycles A} (ha : IsUnit (zeroCycleClass A a))
    (h : y * a.1 ∈ homogeneousBoundaries A q) : y ∈ homogeneousBoundaries A q := by
  obtain ⟨u, hu⟩ := ha.exists_right_inv
  obtain ⟨b, rfl⟩ := zeroCycleClass_surjective u
  have h₁ := mul_sub_mul_mem_boundaries hy
    (show zeroCycleClass A 1 = zeroCycleClass A (a * b) by rw [map_one, map_mul, hu])
  have h₂ := mul_zeroCycle_mem_boundaries h b
  have h₃ := add_mem h₁ h₂
  simpa [mul_assoc] using h₃

namespace IsHomologyLocalization

variable {f : A ⟶ E} {c c' : zeroCycles A}

/-- Localisation depends only on the class of the cycle. -/
theorem congr (h : IsHomologyLocalization f c q)
    (hc : zeroCycleClass A c' = zeroCycleClass A c) : IsHomologyLocalization f c' q := by
  have hpow : ∀ n : ℕ, zeroCycleClass A (c' ^ n) = zeroCycleClass A (c ^ n) := fun n => by
    rw [map_pow, map_pow, hc]
  have hf : ∀ a b : zeroCycles A, zeroCycleClass A a = zeroCycleClass A b →
      zeroCycleClass E (zeroCyclesMap f a) = zeroCycleClass E (zeroCyclesMap f b) := fun a b e => by
    rw [← homologyZeroMap_zeroCycleClass, e, homologyZeroMap_zeroCycleClass]
  refine ⟨hf _ _ hc ▸ h.1, fun y hy => ?_, fun z hz hfz => ?_⟩
  · obtain ⟨m, z, hz, hb⟩ := h.2.1 y hy
    refine ⟨m, z, hz, ?_⟩
    have := add_mem (mul_sub_mul_mem_boundaries hy (hf _ _ (hpow m))) hb
    rwa [show (zeroCyclesMap f (c ^ m)).1 = f.hom.toAlgHom (c.1 ^ m) from rfl,
      show (zeroCyclesMap f (c' ^ m)).1 = f.hom.toAlgHom (c'.1 ^ m) from rfl,
      sub_add_sub_cancel] at this
  · obtain ⟨N, hN⟩ := h.2.2 z hz hfz
    refine ⟨N, ?_⟩
    have := add_mem (mul_sub_mul_mem_boundaries hz (hpow N)) hN
    rwa [sub_add_cancel] at this

/-- A localisation of homology followed by a map bijective on homology is one. -/
theorem comp_bijective (h : IsHomologyLocalization f c q) (g : E ⟶ B)
    (hg : Function.Bijective (homologyModuleMap g q)) : IsHomologyLocalization (f ≫ g) c q := by
  refine ⟨h.1.map (homologyZeroMap g), fun y hy => ?_, fun z hz hfz => ?_⟩
  · obtain ⟨x, hx⟩ := hg.2 (toHomologyModule B q ⟨y, hy⟩)
    obtain ⟨x, rfl⟩ := toHomologyModule_surjective q x
    rw [homologyModuleMap_toHomologyModule, toHomologyModule_eq_iff] at hx
    obtain ⟨m, z, hz, hb⟩ := h.2.1 x.1 x.2
    refine ⟨m, z, hz, ?_⟩
    have := sub_mem (map_mem_boundaries g hb)
      (mul_zeroCycle_mem_boundaries hx (zeroCyclesMap (f ≫ g) (c ^ m)))
    rw [map_sub, map_mul, sub_mul] at this
    change g.hom.toAlgHom x.1 * g.hom.toAlgHom (f.hom.toAlgHom (c.1 ^ m)) -
      g.hom.toAlgHom (f.hom.toAlgHom z) -
        (g.hom.toAlgHom x.1 * g.hom.toAlgHom (f.hom.toAlgHom (c.1 ^ m)) -
          y * g.hom.toAlgHom (f.hom.toAlgHom (c.1 ^ m))) ∈ _ at this
    rw [sub_sub_sub_cancel_left] at this
    exact this
  · refine h.2.2 z hz ((toHomologyModule_eq_zero_iff
      (⟨_, map_mem_cycles f hz⟩ : homogeneousCycles E q)).1 (hg.1 ?_))
    rw [map_zero, homologyModuleMap_toHomologyModule]
    exact (toHomologyModule_eq_zero_iff _).2 hfz

/-- A map localises homology at the image of a cycle along a map bijective on homology when the
composite does at the cycle. -/
theorem of_bijective_comp {j : A ⟶ B} {g : B ⟶ E} (h : IsHomologyLocalization (j ≫ g) c q)
    (hj : Function.Bijective (homologyModuleMap j q)) :
    IsHomologyLocalization g (zeroCyclesMap j c) q := by
  refine ⟨h.1, fun y hy => ?_, fun z hz hgz => ?_⟩
  · obtain ⟨m, z, hz, hb⟩ := h.2.1 y hy
    refine ⟨m, j.hom.toAlgHom z, map_mem_cycles j hz, ?_⟩
    convert hb using 1
    change y * g.hom.toAlgHom ((j.hom.toAlgHom c.1) ^ m) - _ = _
    rw [← map_pow]
    rfl
  · obtain ⟨x, hx⟩ := hj.2 (toHomologyModule B q ⟨z, hz⟩)
    obtain ⟨x, rfl⟩ := toHomologyModule_surjective q x
    rw [homologyModuleMap_toHomologyModule, toHomologyModule_eq_iff] at hx
    obtain ⟨N, hN⟩ := h.2.2 x.1 x.2 (by
      have := add_mem (map_mem_boundaries g hx) hgz
      rwa [map_sub, sub_add_cancel] at this)
    refine ⟨N, ?_⟩
    have := sub_mem (map_mem_boundaries j hN)
      (mul_zeroCycle_mem_boundaries hx (zeroCyclesMap j (c ^ N)))
    rw [map_mul, sub_mul] at this
    change j.hom.toAlgHom x.1 * j.hom.toAlgHom (c ^ N).1 -
      (j.hom.toAlgHom x.1 * j.hom.toAlgHom (c ^ N).1 - z * j.hom.toAlgHom (c ^ N).1) ∈ _ at this
    rw [sub_sub_cancel] at this
    convert this using 2
    exact congrArg Subtype.val (map_pow (zeroCyclesMap j) c N).symm

/-- **Two localisations of homology at one cycle agree.** -/
theorem bijective_comparison {g : A ⟶ B} {l : B ⟶ E} (hgl : g ≫ l = f)
    (hg : IsHomologyLocalization g c q) (hf : IsHomologyLocalization f c q) :
    Function.Bijective (homologyModuleMap l q) := by
  subst hgl
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := toHomologyModule_surjective q x
    rw [homologyModuleMap_toHomologyModule, toHomologyModule_eq_zero_iff] at hx
    rw [toHomologyModule_eq_zero_iff]
    obtain ⟨m, z, hz, hb⟩ := hg.2.1 x.1 x.2
    obtain ⟨N, hN⟩ := hf.2.2 z hz (by
      have := sub_mem (mul_zeroCycle_mem_boundaries hx (zeroCyclesMap (g ≫ l) (c ^ m)))
        (map_mem_boundaries l hb)
      rw [map_sub, map_mul] at this
      change l.hom.toAlgHom x.1 * l.hom.toAlgHom (g.hom.toAlgHom (c.1 ^ m)) -
        (l.hom.toAlgHom x.1 * l.hom.toAlgHom (g.hom.toAlgHom (c.1 ^ m)) -
          l.hom.toAlgHom (g.hom.toAlgHom z)) ∈ _ at this
      rw [sub_sub_cancel] at this
      exact this)
    refine mem_boundaries_of_isUnit_mul x.2
      (a := zeroCyclesMap g (c ^ m * c ^ N)) ?_ ?_
    · rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
      exact (hg.1.pow m).mul (hg.1.pow N)
    · have := add_mem (mul_zeroCycle_mem_boundaries hb (zeroCyclesMap g (c ^ N)))
        (map_mem_boundaries g hN)
      rw [map_mul, sub_mul] at this
      change x.1 * g.hom.toAlgHom (c.1 ^ m) * g.hom.toAlgHom (c.1 ^ N) -
        g.hom.toAlgHom z * g.hom.toAlgHom (c.1 ^ N) +
          g.hom.toAlgHom z * g.hom.toAlgHom (c.1 ^ N) ∈ _ at this
      rw [sub_add_cancel, mul_assoc, ← map_mul] at this
      exact this
  · obtain ⟨y, rfl⟩ := toHomologyModule_surjective q y
    obtain ⟨m, z, hz, hb⟩ := hf.2.1 y.1 y.2
    obtain ⟨u, hu⟩ := (hg.1.pow m).exists_right_inv
    obtain ⟨w, rfl⟩ := zeroCycleClass_surjective u
    refine ⟨toHomologyModule B q
      ⟨g.hom.toAlgHom z * w.1, mul_zeroCycle_mem_cycles (map_mem_cycles g hz) w⟩, ?_⟩
    rw [homologyModuleMap_toHomologyModule, toHomologyModule_eq_iff]
    have e : zeroCycleClass E (zeroCyclesMap l (zeroCyclesMap g (c ^ m) * w)) =
        zeroCycleClass E 1 := by
      rw [← homologyZeroMap_zeroCycleClass, map_mul, map_pow, map_pow, hu, map_one, map_one]
    have := sub_mem (mul_sub_mul_mem_boundaries y.2 e)
      (mul_zeroCycle_mem_boundaries hb (zeroCyclesMap l w))
    change y.1 * l.hom.toAlgHom (g.hom.toAlgHom (c.1 ^ m) * w.1) - y.1 * 1 -
      (y.1 * l.hom.toAlgHom (g.hom.toAlgHom (c.1 ^ m)) -
        l.hom.toAlgHom (g.hom.toAlgHom z)) * l.hom.toAlgHom w.1 ∈ _ at this
    rw [mul_one, sub_mul, map_mul, mul_assoc, ← map_mul l.hom.toAlgHom (g.hom.toAlgHom z)] at this
    convert this using 1
    abel

end IsHomologyLocalization

end CommDGAlgCat

namespace DerivedGeometry

open CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A map under which the class of a cycle becomes invertible extends to the localisation. -/
theorem Localisation.exists_lift {A E : CommDGAlgCat.{u} k} (f : A ⟶ E) (a : zeroCycles A)
    (h : IsUnit (zeroCycleClass E (zeroCyclesMap f a))) :
    ∃ l : algebra a ⟶ E, incl a ≫ l = f := by
  obtain ⟨P⟩ := nonempty_squareExtension a
  obtain ⟨u, hu⟩ := h.exists_right_inv
  obtain ⟨v, rfl⟩ := zeroCycleClass_surjective u
  rw [← map_mul, ← map_one (zeroCycleClass E)] at hu
  obtain ⟨b, hb, hdb⟩ := zeroCycleClass_eq_iff.1 hu
  obtain ⟨l, hl, -⟩ := P.exists_desc f (fun _ => v) (fun _ => ⟨b, hb⟩) fun _ => by
    refine hdb.trans (congrArg Subtype.val ?_)
    simp only [← MvPolynomial.coe_eval₂Hom, map_sub, map_mul, map_one,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    rfl
  exact ⟨l, hl⟩

/-- **The glued model.** Semifree algebras with maps to a third that localise homology at cycles
`c`, `d` whose classes there add up to one and whose complements are invertible are localisations
of one semifree algebra, at a cycle and at its complement. -/
theorem exists_gluedModel {X Y Z : (semifreeAlgebras k).Obj} (f : X.1 ⟶ Z.1) (g : Y.1 ⟶ Z.1)
    (c : zeroCycles X.1) (d : zeroCycles Y.1) (hf : ∀ m, IsHomologyLocalization f c m)
    (hg : ∀ m, IsHomologyLocalization g d m)
    (hsum : zeroCycleClass Z.1 (zeroCyclesMap f c + zeroCyclesMap g d) = 1)
    (hc : IsUnit (zeroCycleClass X.1 (1 - c))) (hd : IsUnit (zeroCycleClass Y.1 (1 - d))) :
    ∃ (R X' : (semifreeAlgebras k).Obj) (j : X.1 ⟶ X'.1) (u : X'.1 ⟶ Z.1) (p : R.1 ⟶ X'.1)
      (q : R.1 ⟶ Y.1) (ρ : zeroCycles R.1), j ≫ u = f ∧ p ≫ u = q ≫ g ∧ IsHomologyBijective j ∧
        zeroCycleClass X'.1 (zeroCyclesMap p ρ) = zeroCycleClass X'.1 (zeroCyclesMap j (1 - c)) ∧
        (∀ m, IsHomologyLocalization p ρ m) ∧ ∀ m, IsHomologyLocalization q (1 - ρ) m := by
  obtain ⟨ι, n, u, hju, husurj⟩ := exists_positive_surjective_replacement X f
  let X' := TrivialCells.extensionObj X n
  let j : X.1 ⟶ X'.1 := TrivialCells.incl X.1 n
  have hj : ∀ m, Function.Bijective (homologyModuleMap j m) :=
    TrivialCells.bijective_homologyModuleMap_incl X.1 n
  rw [← map_one (zeroCycleClass Z.1)] at hsum
  obtain ⟨t, ht, hdt⟩ := zeroCycleClass_eq_iff.1 hsum
  obtain ⟨t', ht', rfl⟩ := husurj 0 t (by simpa using ht)
  let dt : zeroCycles X'.1 := ⟨X'.1.obj.d t', by simpa using X'.1.obj.d_mem ht', X'.1.obj.d_d t'⟩
  let c' : zeroCycles X'.1 := zeroCyclesMap j c - dt
  have hc' : zeroCycleClass X'.1 c' = zeroCycleClass X'.1 (zeroCyclesMap j c) := by
    refine zeroCycleClass_eq_iff.2 (neg_mem_iff.1 ?_)
    refine ⟨t', by simpa using ht', ?_⟩
    change X'.1.obj.d t' = -((zeroCyclesMap j c).1 - X'.1.obj.d t' - (zeroCyclesMap j c).1)
    abel
  have hsum' : zeroCyclesMap u c' + zeroCyclesMap g d = 1 := by
    refine Subtype.ext ?_
    change u.hom.toAlgHom (j.hom.toAlgHom c.1 - X'.1.obj.d t') + g.hom.toAlgHom d.1 = 1
    rw [map_sub, u.hom.map_d, hdt]
    change u.hom.toAlgHom (j.hom.toAlgHom c.1) -
      ((f.hom.toAlgHom c.1 + g.hom.toAlgHom d.1) - 1) + g.hom.toAlgHom d.1 = 1
    rw [← show u.hom.toAlgHom (j.hom.toAlgHom c.1) = f.hom.toAlgHom c.1 from
      congrArg (fun φ : X.1 ⟶ Z.1 => φ.hom.toAlgHom c.1) hju]
    abel
  have hu : ∀ m, IsHomologyLocalization u c' m := fun m =>
    (IsHomologyLocalization.of_bijective_comp (hju ▸ hf m) (hj m)).congr hc'
  have hsq := isHomologySquare_resolution u g X'.2.deg_eq_bot Y.2.deg_eq_bot husurj
    fun m e he => exists_cycle_sub_of_add_eq_one (hu m) (hg m) hsum' he
  let P := fibreProduct u g
  let R : (semifreeAlgebras k).Obj := ⟨semifreeResolution P, isSemifree_semifreeResolution P⟩
  let p : R.1 ⟶ X'.1 := resolutionProj P ≫ fibreFst u g
  let q : R.1 ⟶ Y.1 := resolutionProj P ≫ fibreSnd u g
  have hpq : p ≫ u = q ≫ g := ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun z =>
    mem_fibreCarrier.1 ((resolutionProj P).hom.toAlgHom z).2))
  -- the element
  have hx : u.hom.toAlgHom (1 - c').1 = g.hom.toAlgHom d.1 := by
    have := congrArg Subtype.val hsum'
    change u.hom.toAlgHom c'.1 + g.hom.toAlgHom d.1 = 1 at this
    change u.hom.toAlgHom (1 - c'.1) = _
    rw [map_sub, map_one, ← this, add_sub_cancel_left]
  obtain ⟨ρ, hρ, hρp, hρq⟩ := (hsq 0).2.1 _ (1 - c').2 _ d.2 (by
    rw [hx, sub_self]
    exact zero_mem _)
  have hρp' : zeroCycleClass X'.1 (zeroCyclesMap p ⟨ρ, hρ⟩) = zeroCycleClass X'.1 (1 - c') :=
    zeroCycleClass_eq_iff.2 hρp
  have hρq' : zeroCycleClass Y.1 (zeroCyclesMap q ⟨ρ, hρ⟩) = zeroCycleClass Y.1 d :=
    zeroCycleClass_eq_iff.2 hρq
  refine ⟨R, X', j, u, p, q, ⟨ρ, hρ⟩, hju, hpq,
    isHomologyBijective_of_bijective_homologyModuleMap _ hj, ?_, fun m => ?_, fun m => ?_⟩
  · rw [hρp', map_sub, map_one, hc', map_sub (zeroCyclesMap j), map_one (zeroCyclesMap j),
      map_sub, map_one]
  · refine hsq.isHomologyLocalization_fst hpq ?_ ((hg m).congr hρq')
    rw [hρp', map_sub, map_one, hc', ← map_one (zeroCycleClass X'.1), ← map_sub,
      ← map_one (zeroCyclesMap j), ← map_sub, ← homologyZeroMap_zeroCycleClass]
    exact hc.map _
  · refine hsq.symm.isHomologyLocalization_fst hpq.symm ?_ ((hu m).congr ?_)
    · rw [map_sub, map_one, map_sub, map_one, hρq', ← map_one (zeroCycleClass Y.1), ← map_sub]
      exact hd
    · rw [map_sub, map_one, map_sub, map_one, hρp', map_sub, map_one, sub_sub_cancel]

end DerivedGeometry

end
