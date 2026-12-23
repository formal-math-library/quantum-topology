import Canon.AlgebraicGeometry.FarguesFontaine.AffineGrassmannian

universe u

open CategoryTheory TensorProduct PeriodSheaf LaurentPolynomial
open scoped Isocrystal

namespace AlgebraicGroup.Sanity

section Grassmannian

variable {k : Type u} [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
  {A C : Type u} [CommRing A] [CommRing C] [Algebra k A] (θ : A →+* C) (ξ : A)
  (μ : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G)

/-- Right `G(B_dR⁺)`-invariance: `g h` and `g` are the same point of `Gr_G` for `h ∈ G(B_dR⁺)`. -/
theorem mk_mul_bdRPlus (g : G.obj (CommAlgCat.of k (BdR θ ξ)))
    (h : G.obj (CommAlgCat.of k (BdRPlus θ))) :
    (QuotientGroup.mk (g * (G.map (bdRPlusToBdR k θ ξ)).hom h) : BdRAffineGrassmannian G θ ξ) =
      QuotientGroup.mk g := by
  rw [QuotientGroup.eq]
  exact ⟨h⁻¹, by simp⟩

/-- Two trivialisations give the same point of `Gr_G` iff they differ on the right by an element
of `G(B_dR⁺)`. -/
theorem mk_eq_mk_iff (g g' : G.obj (CommAlgCat.of k (BdR θ ξ))) :
    (QuotientGroup.mk g : BdRAffineGrassmannian G θ ξ) = QuotientGroup.mk g' ↔
      ∃ h, g' = g * (G.map (bdRPlusToBdR k θ ξ)).hom h := by
  rw [QuotientGroup.eq, MonoidHom.mem_range]
  exact exists_congr fun h => by rw [eq_inv_mul_iff_mul_eq]; exact eq_comm

/-- Degenerate case: for a trivial group functor, `Gr_G` has at most one point. -/
theorem subsingleton_bdRAffineGrassmannian [∀ R, Subsingleton (G.obj R)] :
    Subsingleton (BdRAffineGrassmannian G θ ξ) :=
  ⟨fun a b => by
    induction a using QuotientGroup.induction_on
    induction b using QuotientGroup.induction_on
    exact congrArg _ (Subsingleton.elim _ _)⟩

/-- Caraiani–Scholze's sign: the point `µ(ξ)⁻¹ G(B_dR⁺)` lies in the Schubert cell of `µ`. -/
theorem inv_xi_mem_schubertCell :
    (QuotientGroup.mk ((μ.app (CommAlgCat.of k (BdR θ ξ))).hom (xiUnit k θ ξ))⁻¹ :
      BdRAffineGrassmannian G θ ξ) ∈ schubertCell G θ ξ μ :=
  ⟨1, by simp⟩

/-- Schubert cells are stable under the left action of `G(B_dR⁺)`. -/
theorem smul_mem_schubertCell (h : G.obj (CommAlgCat.of k (BdRPlus θ)))
    {x : BdRAffineGrassmannian G θ ξ} (hx : x ∈ schubertCell G θ ξ μ) :
    (G.map (bdRPlusToBdR k θ ξ)).hom h • x ∈ schubertCell G θ ξ μ := by
  obtain ⟨h', rfl⟩ := hx
  exact ⟨h * h', by simp [mul_assoc]⟩

/-- Degenerate case: a cocharacter with `µ(ξ) = 1` (e.g. the trivial one) has the base point
`1 · G(B_dR⁺)` as its cell. -/
theorem schubertCell_eq_singleton_of_xi_eq_one
    (hμ : (μ.app (CommAlgCat.of k (BdR θ ξ))).hom (xiUnit k θ ξ) = 1) :
    schubertCell G θ ξ μ = {(QuotientGroup.mk 1 : BdRAffineGrassmannian G θ ξ)} := by
  ext x
  simp only [schubertCell, hμ, inv_one, mul_one, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, rfl⟩
    exact QuotientGroup.eq.2 ⟨h⁻¹, by simp⟩
  · rintro rfl
    exact ⟨1, by simp⟩

variable {θ ξ} {X : Type u} {Ax Cx : X → Type u} [∀ x, CommRing (Ax x)] [∀ x, CommRing (Cx x)]
  [∀ x, Algebra k (Ax x)] {θx : ∀ x, Ax x →+* Cx x} {ξx : ∀ x, Ax x}
  (f : ∀ x, BdRPlus θ →ₐ[k] BdRPlus (θx x))
  (hf : ∀ x, f x (algebraMap A _ ξ) = algebraMap (Ax x) _ (ξx x))

/-- With no points to test, every point of `Gr_G` lies in `Gr_{G,µ}`. -/
theorem schubertLocus_of_isEmpty [IsEmpty X] : schubertLocus G μ f hf = Set.univ :=
  Set.eq_univ_of_forall fun _ x => isEmptyElim x

/-- Testing more points shrinks `Gr_{G,µ}`: the locus for `f` lies in the locus for `f ∘ e`. -/
theorem schubertLocus_subset_comp {X' : Type u} (e : X' → X) :
    schubertLocus G μ f hf ⊆ schubertLocus G μ (fun x' => f (e x')) (fun x' => hf (e x')) :=
  fun _ hy x' => hy (e x')

end Grassmannian

section Tautological

variable {F : Type} [Field F] {H : CommAlgCat.{0} F ⥤ GrpCat.{0}} {V : Type} [AddCommGroup V]
  [Module F V] (ρ : Representation H V)
  (μ : AlgebraicTorus.weilRestrictionGm (F := F) F ⋙ forget₂ CommGrpCat GrpCat ⟶ H)
  (ρμ : AlgebraicTorus.SplitTorusRep F ℤ V)
  (hρμ : ∀ v : V, (ρ.act (CommAlgCat.of F F[T;T⁻¹]) ((μ.app _).hom
      (Units.map (Algebra.TensorProduct.includeRight (R := F) (A := F)
        (B := F[T;T⁻¹])).toMonoidHom (isUnit_T 1).unit))).1 (1 ⊗ₜ v) = ρμ.coaction v)
  (R : CommAlgCat.{0} F)

/-- At the base point `g = 1`, `Fil^i` is the base change of `Fil_{-i}(µ)` (weights `≥ i`). -/
theorem tautologicalFiltration_one (i : ℤ) :
    tautologicalFiltration ρ μ ρμ hρμ R 1 i = (ρμ.ascendingFiltration (-i)).baseChange R := by
  simp only [tautologicalFiltration, map_one, Units.val_one]
  exact Submodule.map_id _

/-- `Fil^•` is descending: `i ≤ j` gives `Fil^j ⊆ Fil^i`. -/
theorem tautologicalFiltration_antitone (g : H.obj R) {i j : ℤ} (hij : i ≤ j) :
    tautologicalFiltration ρ μ ρμ hρμ R g j ≤ tautologicalFiltration ρ μ ρμ hρμ R g i := by
  refine Submodule.map_mono (Submodule.baseChange_mono R ?_)
  unfold AlgebraicTorus.SplitTorusRep.ascendingFiltration
  exact iSup_mono fun n => iSup_mono' fun hn => ⟨by omega, le_rfl⟩

/-- The universal filtration moves with the point: `Fil(g g') = ρ(g) Fil(g')`. -/
theorem tautologicalFiltration_mul (g g' : H.obj R) (i : ℤ) :
    tautologicalFiltration ρ μ ρμ hρμ R (g * g') i =
      (tautologicalFiltration ρ μ ρμ hρμ R g' i).map (ρ.act R g).1 := by
  simp only [tautologicalFiltration, map_mul, Units.val_mul, Module.End.mul_eq_comp,
    Submodule.map_comp]

/-- Leibniz rule over `d`: `∇((r s) ⊗ v) = r ∇(s ⊗ v) + (s dr) ⊗ v`. -/
theorem tautologicalConnection_mul_tmul (r s : R) (v : V) :
    tautologicalConnection V R ((r * s) ⊗ₜ v) =
      r • tautologicalConnection V R (s ⊗ₜ v) + (s • KaehlerDifferential.D F R r) ⊗ₜ v := by
  simp [tautologicalConnection, Derivation.leibniz, TensorProduct.add_tmul,
    TensorProduct.smul_tmul']

end Tautological

end AlgebraicGroup.Sanity
