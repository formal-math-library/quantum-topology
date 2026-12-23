import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductFlat
import Canon.Lemmas.DerivedGeometry.ProperPushforward.CellsComparison
import Canon.Lemmas.DerivedGeometry.ProperPushforward.ExteriorCells

/-!
# The Tor algebra of a quotient cut out by a regular sequence near its support

Let `A` and `C` be algebras with discrete homology and `E.total ⟶ C` a quasi-isomorphism out of a
cell extension of `A`, the composite `A ⟶ C` being onto on `H₀` with kernel `I`.  Suppose a regular
sequence of length `d` spans an ideal between `h I` and `I`, for some `h` in `1 + I`.  Then the
cobase change of the extension to `C` has for homology the exterior algebra over `H₀(C)` on `d`
classes of degree one.

* `DerivedGeometry.CellExtension.exists_exterior_homology_push`: the statement.
-/

universe u

open CategoryTheory CommDGAlgCat RingTheory.Sequence

namespace Module.Basis

variable {R S M N ι : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] [Fintype ι]

/-- A bijective semilinear map over a bijective map of rings carries bases to bases. -/
theorem exists_map_of_bijective {σ : R →+* S} (hσ : Function.Bijective σ) (g : M →ₛₗ[σ] N)
    (hg : Function.Bijective g) (b : Module.Basis ι R M) :
    ∃ b' : Module.Basis ι S N, ∀ i, b' i = g (b i) := by
  have hli : LinearIndependent S fun i => g (b i) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    choose r hr using fun i => hσ.2 (a i)
    simp only [← hr, ← g.map_smulₛₗ, ← map_sum] at ha
    rw [← hr, Fintype.linearIndependent_iff.1 b.linearIndependent r
      ((injective_iff_map_eq_zero g).1 hg.1 _ ha) i, map_zero]
  refine ⟨Module.Basis.mk hli fun y _ => ?_, fun i => Module.Basis.mk_apply hli _ i⟩
  obtain ⟨x, rfl⟩ := hg.2 y
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun i => σ (b.repr x i), by simp only [← g.map_smulₛₗ, ← map_sum, b.sum_repr]⟩

end Module.Basis

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Regularity of a sequence of elements, member by member. -/
theorem mem_span_of_mul_mem_of_isWeaklyRegular {R : Type u} [CommRing R] {d : ℕ} {u : Fin d → R}
    (hu : IsWeaklyRegular R (List.ofFn u)) (j : Fin d) {x : R}
    (h : u j * x ∈ Ideal.span (u '' {l | l < j})) : x ∈ Ideal.span (u '' {l | l < j}) := by
  have hI : Ideal.span (u '' {l | l < j}) = Ideal.ofList ((List.ofFn u).take j) := by
    refine congrArg Ideal.span (Set.ext fun r => ?_)
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_take_iff_getElem, List.getElem_ofFn,
      List.length_ofFn]
    exact ⟨fun ⟨l, hl, e⟩ => ⟨l, lt_min hl l.isLt, e⟩,
      fun ⟨l, hl, e⟩ => ⟨⟨l, (lt_min_iff.1 hl).2⟩, (lt_min_iff.1 hl).1, e⟩⟩
  have h' := hu.1 j (by simp)
  rw [List.getElem_ofFn, isSMulRegular_iff_right_eq_zero_of_smul] at h'
  have := h' (Submodule.Quotient.mk x) (by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul,
      Ideal.mul_top, ← hI]
    exact h)
  rwa [Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top, ← hI] at this

/-- A map bijective on homology reflects boundaries among cycles. -/
theorem IsHomologyBijective.mem_boundaries_of_map_mem {A B : CommDGAlgCat.{u} k} {f : A ⟶ B}
    (hf : IsHomologyBijective f) {q : ℤ} {x : A.obj.carrier} (hx : x ∈ homogeneousCycles A q)
    (h : f.hom.toAlgHom x ∈ homogeneousBoundaries B q) : x ∈ homogeneousBoundaries A q :=
  (toHomologyModule_eq_zero_iff ⟨x, hx⟩).1 ((hf.bijective_homologyModuleMap q).1
    (((homologyModuleMap_toHomologyModule f q ⟨x, hx⟩).trans
      ((toHomologyModule_eq_zero_iff _).2 h)).trans (map_zero _).symm))

set_option synthInstance.maxHeartbeats 100000 in
/-- Along a map bijective on homology, free homology modules and a basis of degree one with product
a basis of degree `d` are carried to the target. -/
theorem exists_exterior_basis_of_bijective {D B : CommDGAlgCat.{u} k} (Ψ : D ⟶ B)
    (hΨ : ∀ n, Function.Bijective (homologyModuleMap Ψ n))
    (hΨ₀ : Function.Bijective (homologyZeroMap Ψ)) {d : ℕ}
    (hzero : ∀ n : ℤ, n < 0 ∨ (d : ℤ) < n → Subsingleton (D.homologyModule n))
    (hfree : ∀ n : ℤ, Module.Free D.homologyZero (D.homologyModule n) ∧
      Module.Finite D.homologyZero (D.homologyModule n))
    (e : Module.Basis (Fin d) D.homologyZero (D.homologyModule 1))
    (b : Module.Basis Unit D.homologyZero (D.homologyModule d))
    (heb : (b () : D.obj.homology) = (List.ofFn fun i => (e i : D.obj.homology)).prod) :
    (∀ n : ℤ, n < 0 ∨ (d : ℤ) < n → Subsingleton (B.homologyModule n)) ∧
    (∀ n : ℤ, Module.Free B.homologyZero (B.homologyModule n) ∧
      Module.Finite B.homologyZero (B.homologyModule n)) ∧
    ∃ e' : Module.Basis (Fin d) B.homologyZero (B.homologyModule 1),
    ∃ b' : Module.Basis Unit B.homologyZero (B.homologyModule d),
      (b' () : B.obj.homology) = (List.ofFn fun i => (e' i : B.obj.homology)).prod := by
  obtain ⟨e', he'⟩ := Module.Basis.exists_map_of_bijective hΨ₀ _ (hΨ 1) e
  obtain ⟨b', hb'⟩ := Module.Basis.exists_map_of_bijective hΨ₀ _ (hΨ d) b
  refine ⟨fun n hn => ?_, fun n => ?_, e', b', ?_⟩
  · have := hzero n hn
    exact (hΨ n).2.subsingleton
  · obtain ⟨hf, hfin⟩ := hfree n
    obtain ⟨c, -⟩ := Module.Basis.exists_map_of_bijective hΨ₀ _ (hΨ n)
      (Module.Free.chooseBasis D.homologyZero (D.homologyModule n))
    exact ⟨.of_basis c, .of_basis c⟩
  · rw [hb']
    refine (congrArg (DGAlgCat.homologyMap Ψ.hom) heb).trans ?_
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    exact (congrArg Subtype.val (he' i)).symm

/-- A map bijective on homology in degree zero is bijective on the ring `H₀`. -/
theorem bijective_homologyZeroMap_of_homologyModuleMap {D B : CommDGAlgCat.{u} k} (Ψ : D ⟶ B)
    (hΨ : Function.Bijective (homologyModuleMap Ψ 0)) :
    Function.Bijective (homologyZeroMap Ψ) :=
  ⟨fun a b e => Subtype.ext (congrArg Subtype.val
    (@hΨ.1 ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ (Subtype.ext (congrArg Subtype.val e :))) :),
    fun b => by
      obtain ⟨a, ha⟩ := hΨ.2 ⟨b.1, b.2⟩
      exact ⟨⟨a.1, a.2⟩, Subtype.ext (congrArg Subtype.val ha :)⟩⟩

namespace CellExtension

attribute [local instance] CellExtension.order

variable [Algebra ℚ k] {A C : CommDGAlgCat.{u} k}

/-- The cobase change of Koszul cells is a cell extension with zero differential, after changing
the cells by primitives of the images of the cycles. -/
theorem exists_bijective_zeroCells {d : ℕ} (t : Fin d → zeroCycles A) (φ : A ⟶ C)
    (y : Fin d → C.obj.carrier) (hy : ∀ j, y j ∈ C.obj.deg 1)
    (hdy : ∀ j, C.obj.d (y j) = φ.hom.toAlgHom (t j).1) :
    ∃ G : (coordinateCells (fun _ : Fin d => (0 : zeroCycles C))).total ⟶
        ((coordinateCells t).push φ).total,
      (coordinateCells fun _ : Fin d => (0 : zeroCycles C)).incl ≫ G =
          ((coordinateCells t).push φ).incl ∧
        Function.Bijective G.hom.toAlgHom := by
  let D := coordinateCells fun _ : Fin d => (0 : zeroCycles C)
  let K := coordinateCells t
  let P := K.push φ
  let v : ULift.{u} (Fin d) → P.total.obj.carrier := fun j =>
    P.gen j - P.incl.hom.toAlgHom (y j.down)
  have hv : ∀ j, v j ∈ P.total.obj.deg ((1 : ℕ) : ℤ) := fun j =>
    sub_mem (P.gen_mem j) (P.incl.hom.map_mem (by simpa using hy j.down))
  have hdv : ∀ j : ULift.{u} (Fin d), P.total.obj.d (v j) =
      P.incl.hom.toAlgHom ((0 : zeroCycles C) : C.obj.carrier) := fun j => by
    show P.total.obj.d (P.gen j - P.incl.hom.toAlgHom (y j.down)) =
      P.incl.hom.toAlgHom (0 : C.obj.carrier)
    refine ((map_sub P.total.obj.d _ _).trans ?_).trans (map_zero P.incl.hom.toAlgHom).symm
    refine sub_eq_zero.2 ((P.d_gen j).trans ((K.pushCoeff_coeff φ _).trans ?_))
    exact ((congrArg P.incl.hom.toAlgHom (hdy j.down)).symm.trans (P.incl.hom.map_d _))
  let G : D.total ⟶ P.total := liftCycles _ _ _ _ P.incl (y := v) hv hdv
  have hG : D.incl ≫ G = P.incl := incl_liftCycles _ _ _ _ P.incl (y := v) hv hdv
  have hGgen : ∀ j, G.hom.toAlgHom (D.gen j) = v j :=
    liftCycles_gen _ _ _ _ P.incl (y := v) hv hdv
  let w : ULift.{u} (Fin d) → D.total.obj.carrier := fun j =>
    D.gen j + D.incl.hom.toAlgHom (y j.down)
  have hw : ∀ j, w j ∈ D.total.obj.deg ((1 : ℕ) : ℤ) := fun j =>
    add_mem (D.gen_mem j) (D.incl.hom.map_mem (by simpa using hy j.down))
  have hdw : ∀ j : ULift.{u} (Fin d), D.total.obj.d (w j) =
      (φ ≫ D.incl).hom.toAlgHom (t j.down).1 := fun j => by
    show D.total.obj.d (D.gen j + D.incl.hom.toAlgHom (y j.down)) =
      D.incl.hom.toAlgHom (φ.hom.toAlgHom (t j.down).1)
    rw [map_add, ← D.incl.hom.map_d, hdy, d_gen_coordinateCells (fun _ => (0 : zeroCycles C)) j.down]
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
  let g : K.total ⟶ D.total := liftCycles _ _ _ _ (φ ≫ D.incl) (y := w) hw hdw
  let H : P.total ⟶ D.total :=
    K.pushDesc φ D.incl g (incl_liftCycles _ _ _ _ (φ ≫ D.incl) (y := w) hw hdw)
  have hHgen : ∀ j, H.hom.toAlgHom (P.gen j) = w j := fun j =>
    (K.pushDesc_gen φ _ _ _ j).trans (liftCycles_gen _ _ _ _ (φ ≫ D.incl) (y := w) hw hdw j)
  have hH : P.incl ≫ H = D.incl := K.incl_pushDesc φ _ _ _
  have h₁ : G ≫ H = 𝟙 D.total := by
    refine hom_ext (by rw [← Category.assoc, hG, hH, Category.comp_id]) fun j => ?_
    show H.hom.toAlgHom (G.hom.toAlgHom (D.gen j)) = D.gen j
    rw [hGgen, map_sub, hHgen]
    exact sub_eq_of_eq_add (congrArg (D.gen j + ·)
      (congrArg (fun F : C ⟶ D.total => F.hom.toAlgHom (y j.down)) hH).symm)
  have h₂ : H ≫ G = 𝟙 P.total := by
    refine hom_ext (by rw [← Category.assoc, hH, hG, Category.comp_id]) fun j => ?_
    show G.hom.toAlgHom (H.hom.toAlgHom (P.gen j)) = P.gen j
    rw [hHgen, map_add, hGgen]
    exact (congrArg (v j + ·)
      (congrArg (fun F : C ⟶ P.total => F.hom.toAlgHom (y j.down)) hG)).trans (sub_add_cancel _ _)
  exact ⟨G, hG, CommDGAlgCat.bijective_toAlgHom (Iso.mk G H h₁ h₂)⟩

/-- Bounding elements of the images give a map out of the cells bounding the cycles. -/
theorem exists_coordinateCellsMap {d : ℕ} (t : Fin d → zeroCycles A) {X : CommDGAlgCat.{u} k}
    (g : A ⟶ X) (x : Fin d → X.obj.carrier) (hx : ∀ j, x j ∈ X.obj.deg 1)
    (hdx : ∀ j, X.obj.d (x j) = g.hom.toAlgHom (t j).1) :
    ∃ F : (coordinateCells t).total ⟶ X, (coordinateCells t).incl ≫ F = g := by
  let y : ULift.{u} (Fin d) → X.obj.carrier := fun j => x j.down
  have hy : ∀ j, y j ∈ X.obj.deg ((1 : ℕ) : ℤ) := fun j => by simpa using hx j.down
  have hdy : ∀ j : ULift.{u} (Fin d), X.obj.d (y j) = g.hom.toAlgHom (t j.down).1 :=
    fun j => hdx j.down
  exact ⟨liftCycles _ _ _ _ g hy hdy, incl_liftCycles _ _ _ _ g hy hdy⟩

set_option synthInstance.maxHeartbeats 100000 in
/-- **The Tor algebra.** For `A` and `C` with discrete homology, a quasi-isomorphism
`r : E.total ⟶ C` and a regular sequence `u` that spans, up to an element `h` with image `1`, the
kernel of the map onto `H₀(C)`, the cobase change of `E` to `C` has free homology modules of finite
rank, zero outside `[0, d]`, and a basis in degree one with product a basis in degree `d`. -/
theorem exists_exterior_homology_push (hA : ∀ m : ℤ, m < 0 → ∀ a ∈ A.obj.deg m, a = 0)
    (hA' : ∀ q : ℤ, q ≠ 0 → homogeneousCycles A q ≤ homogeneousBoundaries A q)
    (hC : ∀ q : ℤ, q ≠ 0 → homogeneousCycles C q ≤ homogeneousBoundaries C q)
    (E : CellExtension A) (r : E.total ⟶ C) (hr : IsHomologyBijective r) {d : ℕ}
    (u : Fin d → A.zeroHomology) (hu : IsWeaklyRegular A.zeroHomology (List.ofFn u))
    (hu₀ : ∀ i, zeroHomologyMap (E.incl ≫ r) (u i) = 0)
    (hφ : Function.Surjective (zeroHomologyMap (E.incl ≫ r))) (h : A.zeroHomology)
    (hh : zeroHomologyMap (E.incl ≫ r) h = 1)
    (hhu : ∀ x, zeroHomologyMap (E.incl ≫ r) x = 0 → h * x ∈ Ideal.span (Set.range u)) :
    Function.Bijective (homologyZeroMap (E.push (E.incl ≫ r)).incl) ∧
    (∀ n : ℤ, n < 0 ∨ (d : ℤ) < n →
      Subsingleton ((E.push (E.incl ≫ r)).total.homologyModule n)) ∧
    (∀ n : ℤ, Module.Free (E.push (E.incl ≫ r)).total.homologyZero
        ((E.push (E.incl ≫ r)).total.homologyModule n) ∧
      Module.Finite (E.push (E.incl ≫ r)).total.homologyZero
        ((E.push (E.incl ≫ r)).total.homologyModule n)) ∧
    ∃ e : Module.Basis (Fin d) (E.push (E.incl ≫ r)).total.homologyZero
        ((E.push (E.incl ≫ r)).total.homologyModule 1),
    ∃ b : Module.Basis Unit (E.push (E.incl ≫ r)).total.homologyZero
        ((E.push (E.incl ≫ r)).total.homologyModule d),
      (b () : (E.push (E.incl ≫ r)).total.obj.homology) =
        (List.ofFn fun i => (e i : (E.push (E.incl ≫ r)).total.obj.homology)).prod := by
  classical
  set φ := E.incl ≫ r
  have hsurj₀ : Function.Surjective (CommDGAlgCat.toZeroHomology A) := Ideal.Quotient.mk_surjective
  choose t ht using fun i => hsurj₀ (u i)
  obtain ⟨h₀, rfl⟩ := hsurj₀ h
  -- a cycle of degree zero killed in `H₀(C)` bounds in the extension
  have hbound : ∀ z : zeroCycles A, zeroHomologyMap φ (CommDGAlgCat.toZeroHomology A z) = 0 →
      E.incl.hom.toAlgHom z.1 ∈ homogeneousBoundaries E.total 0 := fun z hz => by
    obtain ⟨y, hy, hdy⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hz
    exact hr.mem_boundaries_of_map_mem (map_mem_cycles E.incl z.2)
      ⟨y, by simpa using hy, hdy⟩
  choose x hx hdx using fun i => hbound (t i) (by rw [ht]; exact hu₀ i)
  let K := coordinateCells t
  obtain ⟨F, hF⟩ := exists_coordinateCellsMap t E.incl x (fun j => by simpa using hx j) hdx
  have himage : ∀ j : Fin d, (fun l => CommDGAlgCat.toZeroHomology A (t l)) '' {l | l < j} =
      u '' {l | l < j} := fun j => Set.image_congr fun l _ => ht l
  have hK : IsHomologyQuotient K.incl (Ideal.span (Set.range t)) :=
    isHomologyQuotient_coordinateCells hA' t fun j z => by
      rw [himage, ht]
      exact mem_span_of_mul_mem_of_isWeaklyRegular hu j
  have hbij : ∀ n, Function.Bijective (homologyModuleMap (pushMap F hF φ) n) := by
    refine fun n => bijective_homologyModuleMap_pushMap F hF φ h₀ hA' hK
      (fun q hq c hc => hr.mem_boundaries_of_map_mem hc (hC q hq (map_mem_cycles r hc))) (fun c hc => ?_) (fun z hz => ?_) hh hA n
    · let c' : zeroCycles C := ⟨r.hom.toAlgHom c, map_mem_cycles r hc⟩
      obtain ⟨a, ha⟩ := hφ (CommDGAlgCat.toZeroHomology C c')
      obtain ⟨z, rfl⟩ := hsurj₀ a
      obtain ⟨y, hy, hdy⟩ := Ideal.Quotient.eq.1 ha.symm
      have hcz := sub_mem hc (map_mem_cycles E.incl (q := 0) z.2)
      exact ⟨z, hr.mem_boundaries_of_map_mem hcz
        ⟨y, by simpa using hy, hdy.trans (map_sub r.hom.toAlgHom c _).symm⟩⟩
    · have h0 : zeroHomologyMap φ (CommDGAlgCat.toZeroHomology A z) = 0 := by
        obtain ⟨w, hw, hdw⟩ := map_mem_boundaries r hz
        exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨w, by simpa using hw, hdw⟩
      rw [← toZeroHomology_mem_span_iff, map_mul, ← Set.range_comp]
      simpa [Function.comp_def, ht] using hhu _ h0
  have hdy : ∀ j, C.obj.d (r.hom.toAlgHom (x j)) = φ.hom.toAlgHom (t j).1 := fun j =>
    (r.hom.map_d (x j)).symm.trans (congrArg r.hom.toAlgHom (hdx j))
  obtain ⟨G, hG, hGb⟩ := exists_bijective_zeroCells t φ (fun j => r.hom.toAlgHom (x j))
    (fun j => r.hom.map_mem (by simpa using hx j)) hdy
  let D := coordinateCells fun _ : Fin d => (0 : zeroCycles C)
  let Ψ : D.total ⟶ (E.push φ).total := G ≫ pushMap F hF φ
  have hΨ : D.incl ≫ Ψ = (E.push φ).incl := by
    rw [← Category.assoc, hG, incl_pushMap]
  have hΨn : ∀ n, Function.Bijective (homologyModuleMap Ψ n) := fun n => by
    convert (hbij n).comp (bijective_homologyModuleMap_of_bijective_toAlgHom G hGb n) using 1
    funext c
    exact homologyModuleMap_comp_apply G (pushMap F hF φ) n c
  have hΨ₀ := bijective_homologyZeroMap_of_homologyModuleMap Ψ (hΨn 0)
  have hDv : ∀ i, D.val i = 0 := fun i => map_zero _
  let _ : Fintype D.Index := inferInstanceAs (Fintype (ULift.{u} (Fin d)))
  have hcard : Fintype.card D.Index = d := (Fintype.card_ulift _).trans (Fintype.card_fin d)
  obtain ⟨hzero, hfree, e, b, heb⟩ := D.exists_exterior_basis hDv hC (fun _ => rfl) hcard
  refine ⟨?_, exists_exterior_basis_of_bijective Ψ hΨn hΨ₀ hzero hfree e b heb⟩
  rw [← hΨ, homologyZeroMap_comp]
  exact hΨ₀.comp (D.bijective_homologyZeroMap_incl hDv hC fun _ => rfl)

end CellExtension

end DerivedGeometry
