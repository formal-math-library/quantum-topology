import Canon.Lemmas.FurtherNotions.BlobComplex.ActsThrough
import Canon.Lemmas.FurtherNotions.BlobComplex.SumZero
import Canon.Lemmas.StatementNotions.OneBall.Ends
import Canon.Lemmas.StatementNotions.PLBlobAction.Balls
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Boundary
import Canon.Lemmas.StatementNotions.PLCollar.Balls
import Canon.FurtherNotions.BlobComplex.HomeoActions

/-!
# Tests for families of homeomorphisms of intervals acting on the blob complex

On the cylinder over a ball, all actions of the families in which the identity acts as the identity
act through the homeomorphisms; the action by zero does not.  A single homeomorphism of the interval
has at most one product with `Y`, and acts as it.
-/

noncomputable section

namespace FurtherNotions.BlobComplex.HomeoActionsSanity

open CategoryTheory MonoidalCategory Opposite Set Simplicial Topology
open ChainFactorization PLBlob StatementNotions.SimplicialMonoid StatementNotions.ChainPairing

universe w

variable {n : ℕ} {Y : Manifold n} {X : Manifold (n + 1)} {S : SystemOfFields (n + 1)}
  {T : Set (Icc (0 : ℝ) 1)}

/-- **Example**: the families act on the cylinder over a ball through the homeomorphisms, if the
identity acts as the identity. -/
theorem actsThrough_of_isBall {K : Type w} [Field K] {U : LocalRelations S K} (hY : Y.IsBall)
    {C : Set (S.Field (Y.cylinder .unit).boundary)}
    {a : (embeddingChains K T).X ⊗ U.blobComplex C ⟶ U.blobComplex C}
    (ha : vertexChain K 1 ▷ U.blobComplex C ≫ a = (λ_ _).hom) :
    ActsThrough (X := Y.cylinder .unit) U id a :=
  actsThrough_cylinder ((U.exists_isCoherentAction_of_isBall (hY.cylinder .unit) C).imp
    fun _ h => h.2) ha

variable {K : Type w} [CommRing K] {U : LocalRelations S K} {C : Set (S.Field X.boundary)}
  {κ : Y.cylinder .unit → X} {a b : (embeddingChains K T).X ⊗ U.blobComplex C ⟶ U.blobComplex C}

/-- What is homotopic to an action through the homeomorphisms is one. -/
theorem actsThrough_of_homotopy (h : ActsThrough U κ a) (hab : Homotopy a b) :
    ActsThrough U κ b :=
  ⟨h.1, fun e he => (h.2 e he).mono fun _ hN L i j hij =>
    (hN L i j hij).map ((hab.symm.compLeft _).trans ·)⟩

/-- **A single homeomorphism** of the interval has at most one product with `Y`.  It acts, up to
homotopy, as every product except over a small neighbourhood of the boundary of `Y`. -/
theorem eq_and_nonempty_homotopy (ha : ActsThrough U κ a) :
    (∀ (φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (Φ Φ' : X → X),
      IsProductExcept κ ∅ φ Φ → IsProductExcept κ ∅ φ Φ' → Φ = Φ') ∧
    ∀ᶠ N in (𝓝ˢ Y.rim).smallSets, ∀ (φ : (embeddings T) _⦋0⦌)
        (Φ : fixingSubgroup (PLHomeo X.carrier X.carrier)
          (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier)),
      (∀ t, IsProductExcept κ N (φ.1 t) Φ.1) →
        Nonempty (Homotopy (vertexChain K φ ▷ U.blobComplex C ≫ a)
          ((λ_ _).hom ≫ (U.homeoAction C Φ : U.blobComplex C ⟶ U.blobComplex C))) := by
  refine ⟨fun φ Φ Φ' h h' => funext fun x => ?_, ?_⟩
  · by_cases hx : x ∈ range κ
    · obtain ⟨q, rfl⟩ := hx
      obtain ⟨p, hp, h1, h2⟩ := h.2 q
      obtain ⟨p', hp', h1', h2'⟩ := h'.2 q
      obtain rfl : p = p' := Manifold.cylinder_ext
        (Subtype.ext ((h2 (notMem_empty _)).trans (h2' (notMem_empty _)).symm)) (h1.trans h1'.symm)
      exact hp.trans hp'.symm
    · exact (h.1 x hx).trans (h'.1 x hx).symm
  obtain ⟨⟨e, he⟩, h⟩ := ha
  refine (h e he).mono fun N h φ Φ hΦ => ?_
  let σ : (homeoSimplices X X 1).obj (op ⦋0⦌) := homeoSimplices.mk (fun _ => Φ.1)
    Φ.1.isPL.isPLFamily (fun _ => EquivLike.bijective Φ.1) fun _ => Manifold.apply_incl_of_fixes Φ.2
  obtain ⟨h⟩ := h Δ[0] (SSet.const (ULift.up φ)) (SSet.const (ULift.up σ)) fun m s t => hΦ _
  let p : 𝟙_ _ ⟶ (Δ[0] : SSet.{w}).chainComplex (ModuleCat.of K K) :=
    unitHom (simplexChain K (n := 0) (SSet.stdSimplex.const 0 0 _))
  have key {L : SSet.{w}} (v : L _⦋0⦌)
      (b : L.chainComplex (ModuleCat.of K K) ⊗ U.blobComplex C ⟶ U.blobComplex C) :
      p ▷ _ ≫ SSet.chainComplexMap (SSet.const v) (ModuleCat.of K K) ▷ _ ≫ b =
        unitHom (simplexChain K v) ▷ _ ≫ b := by
    rw [← comp_whiskerRight_assoc, unitHom_comp, chainComplexMap_simplexChain]
    exact congrArg (fun v => unitHom (simplexChain K v) ▷ _ ≫ b) <|
      (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => L.map f.op v)
        (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans congr($(L.map_id _) v)
  exact ⟨(Homotopy.ofEq (key _ a).symm).trans ((h.compLeft (p ▷ _)).trans
    (.ofEq ((key _ e).trans (extendsHomeoAction_iff.1 he Φ))))⟩

/-- **Non-example**: identify all fields that have the same boundary value; then the families do not
act through the homeomorphisms if they act by zero. -/
theorem not_actsThrough_zero [Nontrivial K] {x : S.Field X} (hx : S.bd x ∈ C) :
    ¬ActsThrough (.sumZero S K) κ
      (0 : (embeddingChains K T).X ⊗ (LocalRelations.sumZero S K).blobComplex C ⟶ _) := fun h => by
  obtain ⟨N, h⟩ := (eq_and_nonempty_homotopy h).2.exists
  obtain ⟨h⟩ := h 1 1 fun t => ⟨fun _ _ => rfl, fun q => ⟨q, rfl, rfl, fun _ => rfl⟩⟩
  refine (isEmpty_homotopy_sumZero K hx).false ?_
  rw [map_one, map_one, Limits.comp_zero] at h
  exact (Homotopy.ofEq ((λ_ _).inv_hom_id.symm.trans (congrArg (_ ≫ ·)
    (Category.comp_id _).symm))).trans ((h.symm.compLeft (λ_ _).inv).trans
      (.ofEq Limits.comp_zero))

/-- The product of `Y` and a homeomorphism of the interval fixes the boundary if `Y` has none. -/
theorem cylinderHomeo_mem (hY : Y.rim = ∅) (f : OneBall.unit ⟶ OneBall.unit) :
    Y.cylinderHomeo f ∈ fixingSubgroup (PLHomeo (Y.cylinder .unit).carrier _)
      (Subtype.val ⁻¹' (Y.cylinder .unit).boundary.carrier : Set (Y.cylinder .unit).carrier) := by
  refine (mem_fixingSubgroup_iff _).2 fun q hq => ?_
  have h (t : OneBall.unit.carrier) (ht : f.1 t = t) (y : Y) (hq : Y.cylinderHeight .unit q = t) :
      Y.cylinderHomeo f q = q :=
    Manifold.cylinder_ext ((congrArg f.1 hq).trans (ht.trans hq.symm)) rfl
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ :=
    Y.mem_range_cylinder_incl.1 (Manifold.mem_range_incl.2 hq)
  · exact h _ (OneBall.map_first f) y rfl
  · exact h _ (OneBall.map_last f) y rfl
  · exact (hY.subset (Y.bdryIncl_mem_rim (Y.bdry.cylinderProj _ y))).elim

/-- If `Y` has no boundary, then an increasing homeomorphism `f` of the interval acts on the blob
complex of the cylinder as **`Y × f`** does. -/
theorem nonempty_homotopy_cylinder {C : Set (S.Field (Y.cylinder .unit).boundary)}
    {a : (embeddingChains K ∅).X ⊗ U.blobComplex C ⟶ U.blobComplex C}
    (ha : ActsThrough (X := Y.cylinder .unit) U id a) (hY : Y.rim = ∅)
    (f : OneBall.unit ⟶ OneBall.unit) :
    Nonempty (Homotopy (vertexChain K ⟨fun _ x => f.1 x, f.1.isPL.isPLFamily, fun _ =>
        f.2.strictMono_of_injective (EquivLike.injective f.1), fun _ _ h => h.elim⟩ ▷ _ ≫ a)
      ((λ_ _).hom ≫ (U.homeoAction C ⟨Y.cylinderHomeo f, fixingSubgroup_le_stabilizer C
        (cylinderHomeo_mem hY f)⟩ : U.blobComplex C ⟶ U.blobComplex C))) := by
  have h := (eq_and_nonempty_homotopy ha).2
  rw [hY, nhdsSet_empty, Filter.smallSets_bot, Filter.eventually_pure] at h
  exact h _ ⟨_, cylinderHomeo_mem hY f⟩ fun t =>
    ⟨fun x hx => (hx ⟨x, rfl⟩).elim, fun q => ⟨_, rfl, rfl, fun _ => rfl⟩⟩

end FurtherNotions.BlobComplex.HomeoActionsSanity

end
