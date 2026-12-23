import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareCells

/-!
# Extensions by square cells of semifree algebras are semifree

An extension by square cells is determined up to isomorphism by its equations, so it is isomorphic
to the extension by cells attached in two stages, the variables and then the generators of degree
one; the latter is semifree when the base is.

## Main results

* `DerivedGeometry.isSemifree_of_iso`: semifree algebras are stable under isomorphism.
* `DerivedGeometry.SquareExtension.nonempty_iso`: uniqueness.
* `DerivedGeometry.SquareExtension.isSemifree`: semifreeness.
-/

universe u

open CategoryTheory MvPolynomial

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Semifree algebras are stable under isomorphism. -/
theorem isSemifree_of_iso {A B : CommDGAlgCat.{u} k} (e : A ≅ B) (hA : IsSemifree A) :
    IsSemifree B := by
  obtain ⟨ι, o, x, deg, hx, hxx, b, hb⟩ := hA
  let e' : A.obj.carrier ≃ₗ[k] B.obj.carrier :=
    LinearEquiv.ofLinearMap e.hom.hom.toAlgHom.toLinearMap e.inv.hom.toAlgHom.toLinearMap
      (LinearMap.ext fun a => congrArg (fun h : B ⟶ B => h.hom.toAlgHom a) e.inv_hom_id)
      (LinearMap.ext fun a => congrArg (fun h : A ⟶ A => h.hom.toAlgHom a) e.hom_inv_id)
  refine ⟨ι, o, fun i => e.hom.hom.toAlgHom (x i), deg, fun i => e.hom.hom.map_mem (hx i),
    fun i hi => by rw [← map_mul, hxx i hi, map_zero], b.map e', fun j => ?_⟩
  rw [Module.Basis.map_apply, hb]
  show e.hom.hom.toAlgHom (orderedMonomial x j.1) = _
  simp [orderedMonomial, map_list_prod, List.map_map, Function.comp_def]

/-- The map out of cells attached along cycles, with its two equations. -/
theorem exists_liftCycles [Algebra ℚ k] {R T : CommDGAlgCat.{u} k} {σ : Type u} (n : σ → ℕ)
    (z : σ → R.obj.carrier) (hz : ∀ i, z i ∈ R.obj.deg ((n i : ℤ) - 1))
    (hdz : ∀ i, R.obj.d (z i) = 0) (g : R ⟶ T) {y : σ → T.obj.carrier}
    (hy : ∀ i, y i ∈ T.obj.deg (n i : ℤ)) (h : ∀ i, T.obj.d (y i) = g.hom.toAlgHom (z i)) :
    ∃ F : (CellExtension.ofCycles R n z hz hdz).total ⟶ T,
      (CellExtension.ofCycles R n z hz hdz).incl ≫ F = g ∧
        ∀ i, F.hom.toAlgHom ((CellExtension.ofCycles R n z hz hdz).gen i) = y i :=
  ⟨CellExtension.liftCycles n z hz hdz g hy h,
    CellExtension.incl_lift (E := CellExtension.ofCycles R n z hz hdz) g hy _,
    CellExtension.lift_gen (E := CellExtension.ofCycles R n z hz hdz) g hy _⟩

/-- Free variables of degree zero over a semifree algebra. -/
theorem exists_variableCells [Algebra ℚ k] {R : CommDGAlgCat.{u} k} (hR : IsSemifree R) (n : ℕ) :
    ∃ (E : CommDGAlgCat.{u} k) (ι : R ⟶ E) (X : Fin n → CommDGAlgCat.zeroCycles E),
      IsSemifree E ∧
      (∀ {T : CommDGAlgCat.{u} k} (g : R ⟶ T) (a : Fin n → CommDGAlgCat.zeroCycles T),
        ∃ h : E ⟶ T, ι ≫ h = g ∧ ∀ i, CommDGAlgCat.zeroCyclesMap h (X i) = a i) ∧
      ∀ {T : CommDGAlgCat.{u} k} {h h' : E ⟶ T}, ι ≫ h = ι ≫ h' →
        (∀ i, CommDGAlgCat.zeroCyclesMap h (X i) = CommDGAlgCat.zeroCyclesMap h' (X i)) →
          h = h' := by
  let σ := ULift.{u} (Fin n)
  have hz : ∀ _ : σ, (0 : R.obj.carrier) ∈ R.obj.deg (((0 : ℕ) : ℤ) - 1) := fun _ => zero_mem _
  have hdz : ∀ _ : σ, R.obj.d 0 = 0 := fun _ => map_zero _
  refine ⟨(CellExtension.ofCycles R (fun _ : σ => 0) (fun _ => 0) hz hdz).total,
    (CellExtension.ofCycles R (fun _ : σ => 0) (fun _ => 0) hz hdz).incl,
    fun i => ⟨(CellExtension.ofCycles R (fun _ : σ => 0) (fun _ => 0) hz hdz).gen (ULift.up i),
      CellExtension.gen_mem (CellExtension.ofCycles R (fun _ : σ => 0) (fun _ => 0) hz hdz)
        (ULift.up i), ?_⟩,
    CellExtension.isSemifree_total _ hR, ?_, ?_⟩
  · exact (CellExtension.ofCycles_d_gen (B := R) (fun _ : σ => 0) (fun _ => 0) hz hdz
      (ULift.up i)).trans (map_zero _)
  · intro T g a
    obtain ⟨h, hh, hy⟩ := exists_liftCycles (fun _ : σ => 0) (fun _ => 0) hz hdz g
      (y := fun i => (a i.down).1) (fun i => (a i.down).2.1)
      fun i => (a i.down).2.2.trans (map_zero _).symm
    exact ⟨h, hh, fun i => Subtype.ext (hy (ULift.up i))⟩
  · intro T h h' e₁ e₂
    exact CellExtension.hom_ext (E := CellExtension.ofCycles R (fun _ : σ => 0) (fun _ => 0) hz hdz)
      e₁ fun i => congrArg Subtype.val (e₂ i.down)

/-- Generators of degree one bounding given cycles over a semifree algebra. -/
theorem exists_boundingCells [Algebra ℚ k] {R : CommDGAlgCat.{u} k} (hR : IsSemifree R) {n : ℕ}
    (F : Fin n → CommDGAlgCat.zeroCycles R) :
    ∃ (E : CommDGAlgCat.{u} k) (ι : R ⟶ E) (Y : Fin n → E.obj.deg 1),
      IsSemifree E ∧ (∀ l, E.obj.d (Y l).1 = (CommDGAlgCat.zeroCyclesMap ι (F l)).1) ∧
      (∀ {T : CommDGAlgCat.{u} k} (g : R ⟶ T) (b : Fin n → T.obj.deg 1),
        (∀ l, T.obj.d (b l).1 = (CommDGAlgCat.zeroCyclesMap g (F l)).1) →
          ∃ h : E ⟶ T, ι ≫ h = g ∧ ∀ l, h.hom.toAlgHom (Y l).1 = (b l).1) ∧
      ∀ {T : CommDGAlgCat.{u} k} {h h' : E ⟶ T}, ι ≫ h = ι ≫ h' →
        (∀ l, h.hom.toAlgHom (Y l).1 = h'.hom.toAlgHom (Y l).1) → h = h' := by
  let σ := ULift.{u} (Fin n)
  let z : σ → R.obj.carrier := fun l => (F l.down).1
  have hz : ∀ l : σ, z l ∈ R.obj.deg (((1 : ℕ) : ℤ) - 1) := fun l => by
    simpa using (F l.down).2.1
  have hdz : ∀ l : σ, R.obj.d (z l) = 0 := fun l => (F l.down).2.2
  refine ⟨(CellExtension.ofCycles R (fun _ : σ => 1) z hz hdz).total,
    (CellExtension.ofCycles R (fun _ : σ => 1) z hz hdz).incl,
    fun l => ⟨(CellExtension.ofCycles R (fun _ : σ => 1) z hz hdz).gen (ULift.up l),
      CellExtension.gen_mem (CellExtension.ofCycles R (fun _ : σ => 1) z hz hdz) (ULift.up l)⟩,
    CellExtension.isSemifree_total _ hR,
    fun l => CellExtension.ofCycles_d_gen (B := R) (fun _ : σ => 1) z hz hdz (ULift.up l), ?_, ?_⟩
  · intro T g b hb
    obtain ⟨h, hh, hy⟩ := exists_liftCycles (fun _ : σ => 1) z hz hdz g
      (y := fun i => (b i.down).1) (fun i => (b i.down).2) fun i => hb i.down
    exact ⟨h, hh, fun l => hy (ULift.up l)⟩
  · intro T h h' e₁ e₂
    exact CellExtension.hom_ext (E := CellExtension.ofCycles R (fun _ : σ => 1) z hz hdz) e₁
      fun i => e₂ i.down

namespace SquareExtension

variable {R E E' : CommDGAlgCat.{u} k} {ι : R ⟶ E} {ι' : R ⟶ E'} {n : ℕ}
  {f : Fin n → MvPolynomial (Fin n) (CommDGAlgCat.zeroCycles R)}

/-- The map from one extension to another with the same equations. -/
theorem exists_comparison (P : SquareExtension ι f) (P' : SquareExtension ι' f) :
    ∃ h : E ⟶ E', ι ≫ h = ι' ∧ (∀ i, CommDGAlgCat.zeroCyclesMap h (P.x i) = P'.x i) ∧
      ∀ i, h.hom.toAlgHom (P.y i).1 = (P'.y i).1 :=
  P.exists_desc ι' P'.x P'.y P'.d_y

/-- **Uniqueness**: extensions by square cells with the same equations are isomorphic. -/
theorem nonempty_iso (P : SquareExtension ι f) (P' : SquareExtension ι' f) :
    Nonempty (E ≅ E') := by
  obtain ⟨h, h₁, h₂, h₃⟩ := exists_comparison P P'
  obtain ⟨h', h₁', h₂', h₃'⟩ := exists_comparison P' P
  refine ⟨⟨h, h', P.hom_ext ?_ (fun i => ?_) fun i => ?_,
    P'.hom_ext ?_ (fun i => ?_) fun i => ?_⟩⟩
  · rw [← Category.assoc, h₁, h₁', Category.comp_id]
  · exact (congrArg (CommDGAlgCat.zeroCyclesMap h') (h₂ i)).trans (h₂' i)
  · exact (congrArg h'.hom.toAlgHom (h₃ i)).trans (h₃' i)
  · rw [← Category.assoc, h₁', h₁, Category.comp_id]
  · exact (congrArg (CommDGAlgCat.zeroCyclesMap h) (h₂' i)).trans (h₂ i)
  · exact (congrArg h.hom.toAlgHom (h₃' i)).trans (h₃ i)

/-- The equations can be solved by cells attached in two stages over a semifree algebra. -/
theorem exists_isSemifree [Algebra ℚ k] (hR : IsSemifree R)
    (f : Fin n → MvPolynomial (Fin n) (CommDGAlgCat.zeroCycles R)) :
    ∃ (E : CommDGAlgCat.{u} k) (ι : R ⟶ E),
      IsSemifree E ∧ Nonempty (SquareExtension ι f) := by
  obtain ⟨E₁, ι₁, X, hE₁, hd₁, hu₁⟩ := exists_variableCells hR n
  obtain ⟨E₂, ι₂, Y, hE₂, hY, hd₂, hu₂⟩ := exists_boundingCells hE₁ fun l =>
    eval₂ (CommDGAlgCat.zeroCyclesMap ι₁).toRingHom X (f l)
  refine ⟨E₂, ι₁ ≫ ι₂, hE₂, ⟨{
    x := fun i => CommDGAlgCat.zeroCyclesMap ι₂ (X i)
    y := Y
    d_y := fun l => ?_
    exists_desc := fun {T} g a b hab => ?_
    hom_ext := fun {T} {h h'} e₁ e₂ e₃ => ?_ }⟩⟩
  · exact (hY l).trans (congrArg Subtype.val
      (eval₂_comp_left (CommDGAlgCat.zeroCyclesMap ι₂).toRingHom _ X (f l)))
  · obtain ⟨g₁, hg₁, hX⟩ := hd₁ g a
    obtain ⟨g₂, hg₂, hb⟩ := hd₂ g₁ b fun l => by
      refine (hab l).trans (congrArg Subtype.val (Eq.symm ?_))
      refine (eval₂_comp_left (CommDGAlgCat.zeroCyclesMap g₁).toRingHom _ X (f l)).trans ?_
      rw [show (⇑(CommDGAlgCat.zeroCyclesMap g₁).toRingHom ∘ X) = a from funext hX, ← hg₁]
      rfl
    refine ⟨g₂, by rw [Category.assoc, hg₂, hg₁], fun i => ?_, hb⟩
    rw [← hX i, ← hg₂]
    rfl
  · exact hu₂ (hu₁ ((Category.assoc _ _ _).symm.trans (e₁.trans (Category.assoc _ _ _))) e₂) e₃

/-- **An extension of a semifree algebra by square cells is semifree.** -/
theorem isSemifree [Algebra ℚ k] (P : SquareExtension ι f) (hR : IsSemifree R) : IsSemifree E := by
  obtain ⟨E', ι', hE', ⟨P'⟩⟩ := exists_isSemifree hR f
  obtain ⟨e⟩ := nonempty_iso P' P
  exact isSemifree_of_iso e hE'

end SquareExtension

end DerivedGeometry
