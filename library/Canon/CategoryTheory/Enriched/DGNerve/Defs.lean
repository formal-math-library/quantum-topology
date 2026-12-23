import Canon.AlgebraicTopology.DoldKan.GammaLax.Defs
import Canon.CategoryTheory.Enriched.DifferentialGraded
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Enriched.Opposite

universe w u

open CategoryTheory Limits HomologicalComplex AlgebraicTopology Simplicial MonoidalCategory
open Opposite

noncomputable section

namespace DGNerve

/-- `τ≥0 : Ch(ℤ) → Ch(ℤ)_{≥0}`, the pack's `ChainComplex.truncGEZero`. -/
abbrev τ : ChainComplex A ℤ ⥤ ChainComplex A ℕ := ChainComplex.truncGEZero A

/-- The inclusion `(τ≥0 K)_i → K_i` (Mathlib's `truncLE'ToRestriction`, monic: TruncLE.lean:168). -/
abbrev ιτ (K : ChainComplex A ℤ) (i : ℕ) : (τ.obj K).X i ⟶ K.X (-(0 - (i : ℤ))) :=
  (((ChainComplex.cochainComplexEquivalence A).functor.obj K).truncLE'ToRestriction
    (ComplexShape.embeddingUpIntLE 0)).f i

/-- The data of a lax structure on `τ≥0`. -/
structure TruncData where
  /-- The unit `ℤ[0] → τ≥0 ℤ[0]`. -/
  ε : 𝟙_ (ChainComplex A ℕ) ⟶ τ.obj (𝟙_ (ChainComplex A ℤ))
  /-- The product `τ≥0 K ⊗ τ≥0 L → τ≥0 (K ⊗ L)`. -/
  μ : ∀ K L : ChainComplex A ℤ, τ.obj K ⊗ τ.obj L ⟶ τ.obj (K ⊗ L)

/-- The pin of `μ`: on the summand `(τK)_a ⊗ (τL)_b`, followed by the monic inclusion, it is
`ιτ ⊗ ιτ` into the summand `K_a ⊗ L_b` of `K ⊗ L`. This determines `μ`. -/
def TruncMuPin (D : TruncData) : Prop :=
  ∀ (K L : ChainComplex A ℤ) (a b i : ℕ) (h : a + b = i),
    ιMapBifunctor (τ.obj K) (τ.obj L) (curriedTensor A) (ComplexShape.down ℕ) a b i h ≫
        (D.μ K L).f i ≫ ιτ (K ⊗ L) i =
      (ιτ K a ⊗ₘ ιτ L b) ≫ ιMapBifunctor K L (curriedTensor A) (ComplexShape.down ℤ)
        (-(0 - (a : ℤ))) (-(0 - (b : ℤ))) (-(0 - (i : ℤ)))
        (by change -(0 - (a : ℤ)) + -(0 - (b : ℤ)) = -(0 - (i : ℤ)); omega)

/-- The pin of `ε`: in degree `0` it is the identity of `ℤ`, through the inclusion. -/
def TruncEpsPin (D : TruncData) : Prop :=
  D.ε.f 0 ≫ ιτ (𝟙_ (ChainComplex A ℤ)) 0 =
    (singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ A)).hom ≫
      (singleObjXIsoOfEq (ComplexShape.down ℤ) 0 (𝟙_ A) (-(0 - ((0 : ℕ) : ℤ)))
        (by omega)).inv

/-- The lax-monoidal laws of `TruncData`, as Mathlib states them. -/
structure TruncLaws (D : TruncData) : Prop where
  /-- `μ` natural on the left. -/
  natL : ∀ {K K' : ChainComplex A ℤ} (f : K ⟶ K') (L : ChainComplex A ℤ),
    τ.map f ▷ τ.obj L ≫ D.μ K' L = D.μ K L ≫ τ.map (f ▷ L)
  /-- `μ` natural on the right. -/
  natR : ∀ (K : ChainComplex A ℤ) {L L' : ChainComplex A ℤ} (g : L ⟶ L'),
    τ.obj K ◁ τ.map g ≫ D.μ K L' = D.μ K L ≫ τ.map (K ◁ g)
  /-- Associativity. -/
  assoc : ∀ K L M : ChainComplex A ℤ,
    D.μ K L ▷ τ.obj M ≫ D.μ (K ⊗ L) M ≫ τ.map (α_ K L M).hom =
      (α_ (τ.obj K) (τ.obj L) (τ.obj M)).hom ≫ τ.obj K ◁ D.μ L M ≫ D.μ K (L ⊗ M)
  /-- Left unitality. -/
  unitL : ∀ K : ChainComplex A ℤ,
    (λ_ (τ.obj K)).hom = D.ε ▷ τ.obj K ≫ D.μ (𝟙_ _) K ≫ τ.map (λ_ K).hom
  /-- Right unitality. -/
  unitR : ∀ K : ChainComplex A ℤ,
    (ρ_ (τ.obj K)).hom = τ.obj K ◁ D.ε ≫ D.μ K (𝟙_ _) ≫ τ.map (ρ_ K).hom

/-- M4: `τ≥0` is lax monoidal, from pinned data and its laws. -/
@[instance_reducible]
def truncLax (D : TruncData) (h : TruncLaws D) : τ.LaxMonoidal where
  ε := D.ε
  μ := D.μ
  μ_natural_left f L := h.natL f L
  μ_natural_right K g := h.natR K g
  associativity K L M := h.assoc K L M
  left_unitality K := h.unitL K
  right_unitality K := h.unitR K

/-- The composite `Ch(ℤ) → Ch(ℤ)_{≥0} → Fun(Δ^op, ℤ-Mod) → Set_Δ` of Construction 1.3.1.13.
This is the model over `ModuleCat ℤ`; the printed carrier, over `Ab`, is the library's
`ChainComplex.dkNerve`. -/
abbrev dkNerveA : ChainComplex A ℤ ⥤ SSet.{0} := τ ⋙ Idempotents.DoldKan.Γ ⋙ UFun

/-- Every law of the lax structure on `dkNerveA` for the `τ≥0` data `D`: a `Prop`, no datum. -/
structure LaxLaws (D : TruncData) : Prop where
  /-- The pin of `μ`. -/
  pinμ : TruncMuPin D
  /-- The pin of `ε`. -/
  pinε : TruncEpsPin D
  /-- The laws of `D`. -/
  laws : TruncLaws D
  /-- The laws of M1–M3. -/
  nLaws : NLaws

/-- M4/M3 joined: `DK ∘ τ≥0` (then forget) is right-lax monoidal (Construction 1.3.1.13). -/
@[instance_reducible]
def dkLax (D : TruncData) (P : LaxLaws D) : dkNerveA.LaxMonoidal :=
  letI := truncLax D P.laws
  letI := gammaLax P.nLaws
  letI := uFunLax
  inferInstance

section M5

variable (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{0} k C]

/-- The hom complexes of a dg category over `k`, as complexes of abelian groups. -/
abbrev homZ (X Y : C) : ChainComplex A ℤ :=
  ((ModuleCat.restrictScalars (algebraMap ℤ k)).mapHomologicalComplex _).obj
    (EnrichedDGCategory.hom (k := k) X Y)

variable {C}

/-- The dg composition on one summand, `Map(Y,Z)_p ⊗ Map(X,Y)_q → Map(X,Z)_n`,
`g ⊗ f ↦ g ∘ f` (Mathlib's `tensorLift` of the `ℤ`-bilinear dg composition). -/
def dgCompSummand (X Y Z : C) (p q n : ℤ) (h : p + q = n) :
    (homZ k C Y Z).X p ⊗ (homZ k C X Y).X q ⟶ (homZ k C X Z).X n :=
  ModuleCat.MonoidalCategory.tensorLift
    (M₁ := (homZ k C Y Z).X p) (M₂ := (homZ k C X Y).X q) (M₃ := (homZ k C X Z).X n)
    (fun g f ↦ EnrichedDGCategory.comp (k := k) p q n h g f)
    (fun g g' f ↦ (EnrichedDGCategory.comp (k := k) p q n h).map_add₂ g g' f)
    (fun c g f ↦ (EnrichedDGCategory.comp (k := k) p q n h).map_smul₂ (algebraMap ℤ k c) g f)
    (fun _ _ _ ↦ map_add _ _ _)
    (fun c g f ↦ (EnrichedDGCategory.comp (k := k) p q n h g).map_smul (algebraMap ℤ k c) f)

/-- Degree `n` of the composition chain map, out of `⨁_{p+q=n} Map(Y,Z)_p ⊗ Map(X,Y)_q`. -/
def dgCompF (X Y Z : C) (n : ℤ) : (homZ k C Y Z ⊗ homZ k C X Y).X n ⟶ (homZ k C X Z).X n :=
  mapBifunctorDesc (c := ComplexShape.down ℤ) fun p q h ↦ dgCompSummand k X Y Z p q n h

/-- M5 law: `dgCompF` commutes with `d` (from Leibniz; no sign in Lurie's order). -/
def DGCompComm (X Y Z : C) : Prop := ∀ n : ℤ,
  dgCompF k X Y Z (n + 1) ≫ (homZ k C X Z).d (n + 1) n =
    (homZ k C Y Z ⊗ homZ k C X Y).d (n + 1) n ≫ dgCompF k X Y Z n

/-- M5: the composition chain map `Map(Y,Z) ⊗ Map(X,Y) → Map(X,Z)`. -/
def dgComp (X Y Z : C) (h : DGCompComm k X Y Z) : homZ k C Y Z ⊗ homZ k C X Y ⟶ homZ k C X Z
    where
  f := dgCompF k X Y Z
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    exact h j

/-- On the summand `p, q`, `dgComp` is `g ⊗ f ↦ g ∘ f`. -/
theorem dgComp_ι (X Y Z : C) (h : DGCompComm k X Y Z) (p q n : ℤ) (hpq : p + q = n) :
    ιMapBifunctor (homZ k C Y Z) (homZ k C X Y) (curriedTensor A) (ComplexShape.down ℤ)
        p q n hpq ≫ (dgComp k X Y Z h).f n = dgCompSummand k X Y Z p q n hpq := by
  change ιMapBifunctor (homZ k C Y Z) (homZ k C X Y) (curriedTensor A) (ComplexShape.down ℤ)
      p q n hpq ≫ mapBifunctorDesc (c := ComplexShape.down ℤ)
        (fun p q h ↦ dgCompSummand k X Y Z p q n h) = _
  exact ι_mapBifunctorDesc _ _ _ _

/-- `dgCompSummand` is `g ⊗ f ↦ g ∘ f`, Lurie's order, no sign. -/
theorem dgCompSummand_tmul (X Y Z : C) (p q n : ℤ) (h : p + q = n)
    (g : (homZ k C Y Z).X p) (f : (homZ k C X Y).X q) :
    dgCompSummand k X Y Z p q n h (g ⊗ₜ f) = EnrichedDGCategory.comp (k := k) p q n h g f :=
  rfl

/-- The identity `ℤ → Map(X,X)_0`, `1 ↦ id_X`. -/
def dgIdF (X : C) : 𝟙_ A ⟶ (homZ k C X X).X 0 :=
  @ModuleCat.ofHom ℤ _ ℤ ((homZ k C X X).X 0) _ _ _ ((homZ k C X X).X 0).isModule
    (@LinearMap.toSpanSingleton ℤ _ _ _ ((homZ k C X X).X 0).isModule
      (EnrichedDGCategory.id (k := k) X))

/-- `id_X` is a cycle (Remark 1.3.1.2), as needed for a chain map out of `ℤ[0]`. -/
def DGIdCycle (X : C) : Prop := dgIdF k X ≫ (homZ k C X X).d 0 (-1) = 0

/-- `dgIdF` sends `1` to `id_X`. -/
theorem dgIdF_one (X : C) : dgIdF k X (1 : ℤ) = EnrichedDGCategory.id (k := k) X := by
  change (algebraMap ℤ k 1) • EnrichedDGCategory.id (k := k) X = _
  rw [map_one, one_smul]

/-- `DGIdCycle` holds in every dg category: `d(id_X) = 0` (Remark 1.3.1.2), read off the pack's
`ZeroCycles.category`. -/
theorem dgIdCycle (X : C) : DGIdCycle k X := by
  ext
  change ((EnrichedDGCategory.hom (k := k) X X).d 0 (-1)).hom (dgIdF k X (1 : ℤ)) = 0
  rw [dgIdF_one]
  exact LinearMap.mem_ker.1
    (𝟙 ((EnrichedDGCategory.ZeroCycles.mk X) : EnrichedDGCategory.ZeroCycles k C) :
      EnrichedDGCategory.ZeroCycles.mk (k := k) X ⟶ .mk X).2

/-- M5: the identity chain map `ℤ[0] → Map(X,X)`, `1 ↦ id_X` (no hypothesis). -/
def dgId (X : C) : 𝟙_ (ChainComplex A ℤ) ⟶ homZ k C X X :=
  mkHomFromSingle (dgIdF k X) fun j hj ↦ by
    obtain rfl : j = -1 := by change j + 1 = 0 at hj; omega
    exact dgIdCycle k X

variable (C) in
/-- The laws of M5 in Lurie's order: chain maps, units, associativity. -/
structure DGLaws : Prop where
  /-- Composition is a chain map. -/
  comm : ∀ X Y Z : C, DGCompComm k X Y Z
  /-- `id_Y ∘ f = f`. -/
  idComp : ∀ X Y : C, dgId k Y ▷ homZ k C X Y ≫ dgComp k X Y Y (comm X Y Y) = (λ_ _).hom
  /-- `g ∘ id_X = g`. -/
  compId : ∀ X Y : C, homZ k C X Y ◁ dgId k X ≫ dgComp k X X Y (comm X X Y) = (ρ_ _).hom
  /-- `(h ∘ g) ∘ f = h ∘ (g ∘ f)`. -/
  assoc : ∀ W X Y Z : C, dgComp k X Y Z (comm X Y Z) ▷ homZ k C W X ≫
      dgComp k W X Z (comm W X Z) =
    (α_ _ _ _).hom ≫ homZ k C Y Z ◁ dgComp k W X Y (comm W X Y) ≫ dgComp k W Y Z (comm W Y Z)

end M5

section M6

variable (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{0} k C]

/-- The underlying simplicial category `C^Δ` of a dg category `C` (a type synonym of `C`). -/
@[nolint unusedArguments]
def CDelta (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{0} k C] : Type u := C

variable {C}

/-- The mapping space `Map_{C^Δ}(X, Y) = DK(τ≥0 Map_C(X, Y))`. -/
abbrev cDeltaHom (X Y : C) : SSet.{0} := dkNerveA.obj (homZ k C X Y)

/-- The identity vertex of `C^Δ`: `ε ≫ DK(id_X)`.
An auxiliary component of `cDelta`, induced by the right-lax structure; no formula is printed. -/
def cDeltaId (D : TruncData) (P : LaxLaws D) (X : C) : 𝟙_ SSet.{0} ⟶ cDeltaHom k X X :=
  (dkLax D P).ε ≫ dkNerveA.map (dgId k X)

/-- The composition of `C^Δ`, in Mathlib's `eComp` order `Map(X,Y) × Map(Y,Z) → Map(X,Z)`:
swap to Lurie's `Map(Y,Z) × Map(X,Y)`, then `μ` in that order, then `DK(∘)`.
An auxiliary component of `cDelta`, induced by the right-lax structure; no formula is printed. -/
def cDeltaComp (D : TruncData) (P : LaxLaws D) (G : DGLaws k C) (X Y Z : C) :
    cDeltaHom k X Y ⊗ cDeltaHom k Y Z ⟶ cDeltaHom k X Z :=
  (β_ _ _).hom ≫ (dkLax D P).μ (homZ k C Y Z) (homZ k C X Y) ≫
    dkNerveA.map (dgComp k X Y Z (G.comm X Y Z))

/-- The enriched-category laws of `C^Δ` for the built identity and composition. -/
structure CDeltaLaws (D : TruncData) (P : LaxLaws D) (G : DGLaws k C) : Prop where
  /-- Left unit. -/
  idComp : ∀ X Y : C, (λ_ _).inv ≫ cDeltaId k D P X ▷ _ ≫ cDeltaComp k D P G X X Y = 𝟙 _
  /-- Right unit. -/
  compId : ∀ X Y : C, (ρ_ _).inv ≫ _ ◁ cDeltaId k D P Y ≫ cDeltaComp k D P G X Y Y = 𝟙 _
  /-- Associativity. -/
  assoc : ∀ W X Y Z : C, (α_ _ _ _).inv ≫ cDeltaComp k D P G W X Y ▷ _ ≫
      cDeltaComp k D P G W Y Z = _ ◁ cDeltaComp k D P G X Y Z ≫ cDeltaComp k D P G W X Z

variable (C) in
/-- The `Ch(ℤ)`-enrichment of `Cᵒᵖ`: `Hom(op Y, op X) := Map(X, Y)`, composition `dgComp`.
Lurie's order is Mathlib's `eComp` order on `Cᵒᵖ`, so no braiding of `Ch(ℤ)` is used.
This construction on `Cᵒᵖ` over `ℤ` is ours, with no source (compare Lurie, HA, Remarks
1.3.1.3 and 1.3.1.4). -/
@[instance_reducible]
def dgOpEnriched (G : DGLaws k C) : EnrichedCategory (ChainComplex A ℤ) Cᵒᵖ where
  Hom y x := homZ k C x.unop y.unop
  id x := dgId k x.unop
  comp z y x := dgComp k x.unop y.unop z.unop (G.comm _ _ _)
  id_comp z y := by
    rw [G.idComp y.unop z.unop]
    exact Iso.inv_hom_id _
  comp_id z y := by
    rw [G.compId y.unop z.unop]
    exact Iso.inv_hom_id _
  assoc w x y z := by
    rw [G.assoc z.unop y.unop x.unop w.unop, Iso.inv_hom_id_assoc]

variable (C) in
/-- The `SSet`-opposite (Mathlib's `EnrichedCategory.opposite`, through the swap) of the
transport of `dgOpEnriched` along `dkLax`; its data are `cDeltaId`, `cDeltaComp` on the nose. -/
@[instance_reducible]
def cDeltaRoad (D : TruncData) (P : LaxLaws D) (G : DGLaws k C) :
    letI := dkLax D P
    letI := dgOpEnriched k C G
    EnrichedCategory SSet.{0} (TransportEnrichment dkNerveA Cᵒᵖ)ᵒᵖ :=
  letI := dkLax D P
  letI := dgOpEnriched k C G
  inferInstance

/-- The laws of `C^Δ` hold: they are the laws of `cDeltaRoad`, read at `op (op X)`. -/
theorem cDeltaLaws (D : TruncData) (P : LaxLaws D) (G : DGLaws k C) : CDeltaLaws k D P G where
  idComp X Y := @EnrichedCategory.id_comp SSet.{0} _ _ _ (cDeltaRoad k C D P G)
    (op (op X)) (op (op Y))
  compId X Y := @EnrichedCategory.comp_id SSet.{0} _ _ _ (cDeltaRoad k C D P G)
    (op (op X)) (op (op Y))
  assoc W X Y Z := @EnrichedCategory.assoc SSet.{0} _ _ _ (cDeltaRoad k C D P G)
    (op (op W)) (op (op X)) (op (op Y)) (op (op Z))

variable (C) in
/-- M6: `C^Δ` as a simplicial category, data built from `D` and proofs of `Prop`s only:
`Map(X,Y) = DK(τ≥0 Map_C(X,Y))`, identity `ε ≫ DK(id)`, composition `β ≫ μ ≫ DK(∘)`. -/
@[instance_reducible]
def cDeltaEnriched (D : TruncData) (P : LaxLaws D) (G : DGLaws k C) :
    EnrichedCategory SSet.{0} (CDelta k C) where
  Hom X Y := cDeltaHom k (C := C) X Y
  id X := cDeltaId k D P (C := C) X
  comp X Y Z := cDeltaComp k D P G (C := C) X Y Z
  id_comp X Y := (cDeltaLaws k D P G).idComp X Y
  comp_id X Y := (cDeltaLaws k D P G).compId X Y
  assoc W X Y Z := (cDeltaLaws k D P G).assoc W X Y Z

end M6

section M6b

/-- The vertex map `Z_0(K) = (τ≥0 K)_0 → (Γ τ≥0 K)_⦋0⦌`: Γ₀'s canonical summand inclusion at
the index `id ⦋0⦌` (Mathlib's `Γ₀.splitting`), NOT read through the Dold–Kan counit. -/
def cycleToVertex (K : ChainComplex A ℤ) :
    (τ.obj K).X 0 ⟶ (Idempotents.DoldKan.Γ.obj (τ.obj K)).obj (op ⦋0⦌) :=
  (DoldKan.Γ₀.splitting (τ.obj K)).ι 0

/-- Every index `A` of the splitting at `⦋0⦌` has length `0` (`A.e` is an epi out of `⦋0⦌`). -/
theorem indexSet_len_zero (A : SimplicialObject.Splitting.IndexSet (op ⦋0⦌)) :
    A.1.unop.len = 0 :=
  Nat.le_zero.1 (SimplexCategory.len_le_of_epi A.e)

/-- The inverse vertex map, built by the splitting: every summand at `⦋0⦌` is `(τ≥0 K)_0`. -/
def vertexToCycle (K : ChainComplex A ℤ) :
    (Idempotents.DoldKan.Γ.obj (τ.obj K)).obj (op ⦋0⦌) ⟶ (τ.obj K).X 0 :=
  (DoldKan.Γ₀.splitting (τ.obj K)).desc (op ⦋0⦌) fun A ↦
    eqToHom (congrArg (τ.obj K).X (indexSet_len_zero A))

/-- `vertexToCycle` is a left inverse of the summand inclusion. -/
theorem cycleToVertex_vertexToCycle (K : ChainComplex A ℤ) :
    cycleToVertex K ≫ vertexToCycle K = 𝟙 _ := by
  have h := (DoldKan.Γ₀.splitting (τ.obj K)).ι_desc (op ⦋0⦌)
    (fun A ↦ eqToHom (congrArg (τ.obj K).X (indexSet_len_zero A)))
    (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌))
  rw [SimplicialObject.Splitting.cofan_inj_id] at h
  exact h

/-- `vertexToCycle` is a right inverse of the summand inclusion (the only index at `⦋0⦌` is
`id`). -/
theorem vertexToCycle_cycleToVertex (K : ChainComplex A ℤ) :
    vertexToCycle K ≫ cycleToVertex K = 𝟙 _ := by
  refine (DoldKan.Γ₀.splitting (τ.obj K)).hom_ext' _ _ fun A ↦ ?_
  refine ((DoldKan.Γ₀.splitting (τ.obj K)).ι_desc_assoc (op ⦋0⦌)
    (fun A ↦ eqToHom (congrArg (τ.obj K).X (indexSet_len_zero A))) A
    (cycleToVertex K)).trans ?_
  obtain rfl : A = SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌) :=
    (SimplicialObject.Splitting.IndexSet.eqId_iff_len_le A).2 (by
      rw [indexSet_len_zero A])
  exact (Category.id_comp _).trans
    (((DoldKan.Γ₀.splitting (τ.obj K)).cofan_inj_id 0).symm.trans (Category.comp_id _).symm)

/-- M6b, data: `Z_0(K) ≅ (Γ τ≥0 K)_⦋0⦌`, both maps built directly. -/
def cycleVertexIso (K : ChainComplex A ℤ) :
    (τ.obj K).X 0 ≅ (Idempotents.DoldKan.Γ.obj (τ.obj K)).obj (op ⦋0⦌) where
  hom := cycleToVertex K
  inv := vertexToCycle K
  hom_inv_id := cycleToVertex_vertexToCycle K
  inv_hom_id := vertexToCycle_cycleToVertex K

variable (k : Type w) [CommRing k] {C : Type u} [EnrichedDGCategory.{0} k C]

/-- The inclusion `(τ≥0 Map(X,Y))_0 → Map(X,Y)_0`, with the index `-(0 - 0)` cast to `0`. -/
def ιτ0 (X Y : C) : (τ.obj (homZ k C X Y)).X 0 ⟶ (homZ k C X Y).X 0 :=
  ιτ (homZ k C X Y) 0 ≫
    ((homZ k C X Y).XIsoOfEq (show -(0 - ((0 : ℕ) : ℤ)) = 0 by omega)).hom

/-- `ιτ0` lands in the cycles: the kernel of `d : Map(X,Y)_0 → Map(X,Y)_{-1}` (a `Prop`). -/
def IotaTauCycle (X Y : C) : Prop := ιτ0 k X Y ≫ (homZ k C X Y).d 0 (-1) = 0

/-- M6b, data: a vertex of `Map_{C^Δ}(X, Y)` gives a morphism `X → Y` of the pack's `C₀`. -/
def vertexHom {X Y : C} (h : IotaTauCycle k X Y)
    (v : (cDeltaHom k X Y).obj (op ⦋0⦌)) :
    EnrichedDGCategory.ZeroCycles.mk (k := k) X ⟶ .mk Y :=
  ⟨(vertexToCycle (homZ k C X Y) ≫ ιτ0 k X Y) v,
    LinearMap.mem_ker.2 (by
      change ((vertexToCycle (homZ k C X Y) ≫ ιτ0 k X Y) ≫ (homZ k C X Y).d 0 (-1)) v = 0
      rw [Category.assoc, h, Limits.comp_zero]
      rfl)⟩

/-- M6b law: the identity vertex goes to `𝟙` of `C₀` (the pack's `id X`). -/
def VertexHomId (D : TruncData) (P : LaxLaws D) (h : ∀ X Y : C, IotaTauCycle k X Y) : Prop :=
  ∀ (X : C) (u : (𝟙_ SSet.{0}).obj (op ⦋0⦌)),
    vertexHom k (h X X) ((cDeltaId k D P X).app (op ⦋0⦌) u) =
      𝟙 ((EnrichedDGCategory.ZeroCycles.mk X) : EnrichedDGCategory.ZeroCycles k C)

/-- M6b law: the composite vertex goes to the composite of `C₀`, `comp 0 0 0 rfl g f`. -/
def VertexHomComp (D : TruncData) (P : LaxLaws D) (G : DGLaws k C)
    (h : ∀ X Y : C, IotaTauCycle k X Y) : Prop :=
  ∀ (X Y Z : C) (f : (cDeltaHom k X Y).obj (op ⦋0⦌)) (g : (cDeltaHom k Y Z).obj (op ⦋0⦌)),
    vertexHom k (h X Z) ((cDeltaComp k D P G X Y Z).app (op ⦋0⦌) (f, g)) =
      vertexHom k (h X Y) f ≫ vertexHom k (h Y Z) g

/-- M6b, data: the functor from vertices of `C^Δ` to the pack's `C₀`, on objects `X ↦ ⟨X⟩` and
on vertices `vertexHom`; its laws are the two `Prop`s above. -/
structure UnderlyingLaws (D : TruncData) (P : LaxLaws D) (G : DGLaws k C) : Prop where
  /-- `ιτ0` lands in the cycles. -/
  cyc : ∀ X Y : C, IotaTauCycle k X Y
  /-- Identities. -/
  id : VertexHomId k D P cyc
  /-- Composites. -/
  comp : VertexHomComp k D P G cyc

end M6b

/-- The cochain complex `n ↦ K_{-n}` whose canonical truncation is `τ≥0 K`. -/
abbrev coch (K : ChainComplex A ℤ) : CochainComplex A ℤ :=
  (ChainComplex.cochainComplexEquivalence A).functor.obj K

/-- The embedding `n ↦ 0 - n` of `ℕ` along which `τ≥0` truncates. -/
abbrev eτ : ComplexShape.Embedding (ComplexShape.down ℕ) (ComplexShape.up ℤ) :=
  ComplexShape.embeddingUpIntLE 0

/-- Degree `0` is the boundary of the truncation. -/
theorem eτ_boundary_zero : eτ.BoundaryLE 0 :=
  (ComplexShape.boundaryLE_embeddingUpIntLE_iff 0 0).2 rfl

/-- A positive degree is not the boundary of the truncation. -/
theorem eτ_not_boundary_succ (n : ℕ) : ¬ eτ.BoundaryLE (n + 1) := fun h ↦
  Nat.succ_ne_zero n ((ComplexShape.boundaryLE_embeddingUpIntLE_iff 0 (n + 1)).1 h)

/-- In degree `0`, the inclusion `ιτ` is the inclusion of the cycles. -/
theorem xIsoCycles_inv_ιτ (K : ChainComplex A ℤ) :
    ((coch K).truncLE'XIsoCycles eτ rfl eτ_boundary_zero).inv ≫ ιτ K 0 =
      (coch K).iCycles (eτ.f 0) := by
  have hb : eτ.op.BoundaryGE 0 :=
    (ComplexShape.Embedding.op_boundaryGE_iff (e := eτ)).2 eτ_boundary_zero
  change (((coch K).op.truncGE'XIsoOpcycles eτ.op rfl hb).unop.symm ≪≫
      ((coch K).opcyclesOpIso (eτ.op.f 0)).unop.symm).inv ≫
      (((coch K).op.restrictionToTruncGE' eτ.op).f 0).unop = (coch K).iCycles (eτ.op.f 0)
  rw [HomologicalComplex.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv _ eτ.op rfl hb]
  have h : ((coch K).sc (eτ.op.f 0)).op.pOpcycles ≫
      ((coch K).sc (eτ.op.f 0)).opcyclesOpIso.hom = ((coch K).sc (eτ.op.f 0)).iCycles.op :=
    ((coch K).sc (eτ.op.f 0)).op_pOpcycles_opcyclesOpIso_hom
  apply Quiver.Hom.op_inj
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.unop_hom, op_comp, Quiver.Hom.op_unop,
    Category.assoc, Iso.inv_hom_id_assoc]
  erw [h]
  simp
  rfl

/-- In a positive degree, the inclusion `ιτ` is the inverse of Mathlib's `truncLE'XIso`. -/
theorem xIso_inv_ιτ (K : ChainComplex A ℤ) (n : ℕ) :
    ((coch K).truncLE'XIso eτ rfl (eτ_not_boundary_succ n)).inv ≫ ιτ K (n + 1) =
      𝟙 ((coch K).X (eτ.f (n + 1))) := by
  have hb : ¬ eτ.op.BoundaryGE (n + 1) := fun h ↦
    eτ_not_boundary_succ n ((ComplexShape.Embedding.op_boundaryGE_iff (e := eτ)).1 h)
  change (((coch K).op.truncGE'XIso eτ.op rfl hb).symm.unop).inv ≫
      (((coch K).op.restrictionToTruncGE' eτ.op).f (n + 1)).unop = _
  rw [HomologicalComplex.restrictionToTruncGE'_f_eq_iso_hom_iso_inv _ eτ.op rfl hb]
  apply Quiver.Hom.op_inj
  simp only [Iso.symm_inv, Iso.unop_inv, op_comp, Quiver.Hom.op_unop, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  simp
  rfl

/-- The inclusion `ιτ` commutes with the differentials. -/
theorem ιτ_comm (K : ChainComplex A ℤ) (i j : ℕ) :
    (τ.obj K).d i j ≫ ιτ K j = ιτ K i ≫ (coch K).d (eτ.f i) (eτ.f j) :=
  (((coch K).truncLE'ToRestriction eτ).comm i j).symm

/-- The inclusion `ιτ` commutes with the differentials, read in `K`'s own indices. -/
theorem ιτ_comm' (K : ChainComplex A ℤ) (i j : ℕ) :
    (τ.obj K).d i j ≫ ιτ K j = ιτ K i ≫ K.d (-(0 - (i : ℤ))) (-(0 - (j : ℤ))) :=
  ιτ_comm K i j

/-- In degree `0`, the inclusion `ιτ` lands in the cycles. -/
theorem ιτ_zero_d (K : ChainComplex A ℤ) : ιτ K 0 ≫ (coch K).d (eτ.f 0) 1 = 0 := by
  have h2 : ((coch K).truncLE'XIsoCycles eτ rfl eτ_boundary_zero).inv ≫ ιτ K 0 ≫
      (coch K).d (eτ.f 0) 1 = 0 := by
    erw [← Category.assoc, xIsoCycles_inv_ιτ, HomologicalComplex.iCycles_d]
  erw [← Iso.hom_inv_id_assoc ((coch K).truncLE'XIsoCycles eτ rfl eτ_boundary_zero)
    (ιτ K 0 ≫ (coch K).d (eτ.f 0) 1), h2, Limits.comp_zero]
  rfl

/-- A map into degree `0` of `τ≥0 M`: a map into `M_0` killed by `d`, lifted to the cycles by
Mathlib's `liftCycles`. -/
def liftτ0 (M : ChainComplex A ℤ) {X : A} (f : X ⟶ (coch M).X (eτ.f 0))
    (hf : f ≫ (coch M).d (eτ.f 0) 1 = 0) : X ⟶ (τ.obj M).X 0 :=
  (coch M).liftCycles f 1 (by simp) hf ≫
    ((coch M).truncLE'XIsoCycles eτ rfl eτ_boundary_zero).inv

/-- `liftτ0` is a lift through the inclusion `ιτ`. -/
@[reassoc]
theorem liftτ0_ιτ (M : ChainComplex A ℤ) {X : A} (f : X ⟶ (coch M).X (eτ.f 0))
    (hf : f ≫ (coch M).d (eτ.f 0) 1 = 0) : liftτ0 M f hf ≫ ιτ M 0 = f := by
  rw [liftτ0]
  erw [Category.assoc, xIsoCycles_inv_ιτ, HomologicalComplex.liftCycles_i]

/-- A map into a positive degree of `τ≥0 M`: a map into `M_{n+1}`, through Mathlib's
`truncLE'XIso`. -/
def liftτS (M : ChainComplex A ℤ) (n : ℕ) {X : A} (f : X ⟶ (coch M).X (eτ.f (n + 1))) :
    X ⟶ (τ.obj M).X (n + 1) :=
  f ≫ ((coch M).truncLE'XIso eτ rfl (eτ_not_boundary_succ n)).inv

/-- `liftτS` is a lift through the inclusion `ιτ`. -/
@[reassoc]
theorem liftτS_ιτ (M : ChainComplex A ℤ) (n : ℕ) {X : A} (f : X ⟶ (coch M).X (eτ.f (n + 1))) :
    liftτS M n f ≫ ιτ M (n + 1) = f := by
  rw [liftτS]
  erw [Category.assoc, xIso_inv_ιτ, Category.comp_id]

section Mu

variable (K L : ChainComplex A ℤ)

/-- The summand map `(τK)_a ⊗ (τL)_b → (K ⊗ L)_{a+b}`: the inclusions, then the summand of
`K ⊗ L`. -/
def muSum (a b i : ℕ) (h : a + b = i) :
    ((curriedTensor A).obj ((τ.obj K).X a)).obj ((τ.obj L).X b) ⟶
      (mapBifunctor K L (curriedTensor A) (ComplexShape.down ℤ)).X (-(0 - (i : ℤ))) :=
  (ιτ K a ⊗ₘ ιτ L b) ≫ ιMapBifunctor K L (curriedTensor A) (ComplexShape.down ℤ)
    (-(0 - (a : ℤ))) (-(0 - (b : ℤ))) (-(0 - (i : ℤ)))
    (by change -(0 - (a : ℤ)) + -(0 - (b : ℤ)) = -(0 - (i : ℤ)); omega)

/-- Degree `i` of the map `τK ⊗ τL → K ⊗ L`, summand by summand. -/
def muOut (i : ℕ) : (mapBifunctor (τ.obj K) (τ.obj L) (curriedTensor A)
    (ComplexShape.down ℕ)).X i ⟶
      (mapBifunctor K L (curriedTensor A) (ComplexShape.down ℤ)).X (-(0 - (i : ℤ))) :=
  mapBifunctorDesc (c := ComplexShape.down ℕ) fun a b h ↦ muSum K L a b i h

/-- `muOut` on a summand is `muSum`. -/
@[reassoc]
theorem ι_muOut (a b i : ℕ) (h : a + b = i) :
    ιMapBifunctor (τ.obj K) (τ.obj L) (curriedTensor A) (ComplexShape.down ℕ) a b i h ≫
      muOut K L i = muSum K L a b i h :=
  ι_mapBifunctorDesc _ _ _ _

/-- The horizontal differential: `muSum` carries the `d ⊗ 1` part of `τK ⊗ τL` to that of
`K ⊗ L`. -/
theorem muSum_d₁ (a b j : ℕ) :
    (ιτ K a ⊗ₘ ιτ L b) ≫ mapBifunctor.d₁ K L (curriedTensor A) (ComplexShape.down ℤ)
        (-(0 - (a : ℤ))) (-(0 - (b : ℤ))) (-(0 - (j : ℤ))) =
      mapBifunctor.d₁ (τ.obj K) (τ.obj L) (curriedTensor A) (ComplexShape.down ℕ) a b j ≫
        muOut K L j := by
  cases a with
  | zero =>
    have h0 : mapBifunctor.d₁ (τ.obj K) (τ.obj L) (curriedTensor A) (ComplexShape.down ℕ)
        0 b j = 0 := mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by simp)
    erw [h0, Limits.zero_comp,
      mapBifunctor.d₁_eq' K L (curriedTensor A) (ComplexShape.down ℤ)
        (show (ComplexShape.down ℤ).Rel (-(0 - ((0 : ℕ) : ℤ))) (-1) by simp) _ _]
    simp only [Linear.comp_units_smul, curriedTensor_map_app]
    erw [tensorHom_comp_whiskerRight_assoc, ιτ_zero_d, MonoidalPreadditive.zero_tensor,
      Limits.zero_comp, smul_zero]
  | succ n =>
    by_cases h : n + b = j
    · erw [mapBifunctor.d₁_eq (τ.obj K) (τ.obj L) (curriedTensor A) (ComplexShape.down ℕ)
        (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl) b j h,
        mapBifunctor.d₁_eq K L (curriedTensor A) (ComplexShape.down ℤ)
        (show (ComplexShape.down ℤ).Rel (-(0 - ((n + 1 : ℕ) : ℤ))) (-(0 - (n : ℤ))) by
          change -(0 - (n : ℤ)) + 1 = -(0 - ((n + 1 : ℕ) : ℤ)); omega) _ _
        (by change -(0 - (n : ℤ)) + -(0 - (b : ℤ)) = -(0 - (j : ℤ)); omega)]
      simp only [Linear.units_smul_comp, Linear.comp_units_smul, curriedTensor_map_app,
        Category.assoc]
      erw [ι_muOut]
      simp only [muSum]
      have hε : ComplexShape.ε₁ (ComplexShape.down ℤ) (ComplexShape.down ℤ)
          (ComplexShape.down ℤ) (-(0 - ((n + 1 : ℕ) : ℤ)), -(0 - (b : ℤ))) =
          ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
            (n + 1, b) := rfl
      rw [hε, ← Category.assoc, ← Category.assoc, tensorHom_comp_whiskerRight,
        whiskerRight_comp_tensorHom, ιτ_comm']
    · have e1 : ιMapBifunctorOrZero (τ.obj K) (τ.obj L) (curriedTensor A) (ComplexShape.down ℕ)
          n b j = 0 := ιMapBifunctorOrZero_eq_zero _ _ _ _ n b j h
      have e2 : ιMapBifunctorOrZero K L (curriedTensor A) (ComplexShape.down ℤ)
          (-(0 - (n : ℤ))) (-(0 - (b : ℤ))) (-(0 - (j : ℤ))) = 0 :=
        ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _
          (by change -(0 - (n : ℤ)) + -(0 - (b : ℤ)) ≠ -(0 - (j : ℤ)); omega)
      erw [mapBifunctor.d₁_eq' (τ.obj K) (τ.obj L) (curriedTensor A) (ComplexShape.down ℕ)
        (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl) b j,
        mapBifunctor.d₁_eq' K L (curriedTensor A) (ComplexShape.down ℤ)
        (show (ComplexShape.down ℤ).Rel (-(0 - ((n + 1 : ℕ) : ℤ))) (-(0 - (n : ℤ))) by
          change -(0 - (n : ℤ)) + 1 = -(0 - ((n + 1 : ℕ) : ℤ)); omega) _ _, e1, e2]
      simp only [Limits.comp_zero, smul_zero, Limits.zero_comp]

/-- The vertical differential: `muSum` carries the `1 ⊗ d` part of `τK ⊗ τL` (sign `(-1)^a`)
to that of `K ⊗ L` (sign `(-1)^a` again). -/
theorem muSum_d₂ (a b j : ℕ) :
    (ιτ K a ⊗ₘ ιτ L b) ≫ mapBifunctor.d₂ K L (curriedTensor A) (ComplexShape.down ℤ)
        (-(0 - (a : ℤ))) (-(0 - (b : ℤ))) (-(0 - (j : ℤ))) =
      mapBifunctor.d₂ (τ.obj K) (τ.obj L) (curriedTensor A) (ComplexShape.down ℕ) a b j ≫
        muOut K L j := by
  cases b with
  | zero =>
    have h0 : mapBifunctor.d₂ (τ.obj K) (τ.obj L) (curriedTensor A) (ComplexShape.down ℕ)
        a 0 j = 0 := mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by simp)
    erw [h0, Limits.zero_comp,
      mapBifunctor.d₂_eq' K L (curriedTensor A) (ComplexShape.down ℤ) _
        (show (ComplexShape.down ℤ).Rel (-(0 - ((0 : ℕ) : ℤ))) (-1) by simp) _]
    simp only [Linear.comp_units_smul, curriedTensor_obj_map]
    erw [tensorHom_comp_whiskerLeft_assoc, ιτ_zero_d, MonoidalPreadditive.tensor_zero,
      Limits.zero_comp, smul_zero]
  | succ n =>
    have hε : (ComplexShape.ε₂ (ComplexShape.down ℤ) (ComplexShape.down ℤ)
        (ComplexShape.down ℤ) (-(0 - (a : ℤ)), -(0 - ((n + 1 : ℕ) : ℤ))) : ℤˣ) =
        ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (a, n + 1) := by
      change Int.negOnePow (-(0 - (a : ℤ))) = (-1 : ℤˣ) ^ a
      rw [zero_sub, neg_neg, Int.negOnePow_def, zpow_natCast]
    by_cases h : a + n = j
    · erw [mapBifunctor.d₂_eq (τ.obj K) (τ.obj L) (curriedTensor A) (ComplexShape.down ℕ) a
        (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl) j h,
        mapBifunctor.d₂_eq K L (curriedTensor A) (ComplexShape.down ℤ) _
        (show (ComplexShape.down ℤ).Rel (-(0 - ((n + 1 : ℕ) : ℤ))) (-(0 - (n : ℤ))) by
          change -(0 - (n : ℤ)) + 1 = -(0 - ((n + 1 : ℕ) : ℤ)); omega) _
        (by change -(0 - (a : ℤ)) + -(0 - (n : ℤ)) = -(0 - (j : ℤ)); omega), hε]
      simp only [Linear.units_smul_comp, Linear.comp_units_smul, curriedTensor_obj_map,
        Category.assoc]
      erw [ι_muOut]
      simp only [muSum]
      rw [← Category.assoc, ← Category.assoc, tensorHom_comp_whiskerLeft,
        whiskerLeft_comp_tensorHom, ιτ_comm']
    · have e1 : ιMapBifunctorOrZero (τ.obj K) (τ.obj L) (curriedTensor A) (ComplexShape.down ℕ)
          a n j = 0 := ιMapBifunctorOrZero_eq_zero _ _ _ _ a n j h
      have e2 : ιMapBifunctorOrZero K L (curriedTensor A) (ComplexShape.down ℤ)
          (-(0 - (a : ℤ))) (-(0 - (n : ℤ))) (-(0 - (j : ℤ))) = 0 :=
        ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _
          (by change -(0 - (a : ℤ)) + -(0 - (n : ℤ)) ≠ -(0 - (j : ℤ)); omega)
      erw [mapBifunctor.d₂_eq' (τ.obj K) (τ.obj L) (curriedTensor A) (ComplexShape.down ℕ) a
        (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl) j,
        mapBifunctor.d₂_eq' K L (curriedTensor A) (ComplexShape.down ℤ) _
        (show (ComplexShape.down ℤ).Rel (-(0 - ((n + 1 : ℕ) : ℤ))) (-(0 - (n : ℤ))) by
          change -(0 - (n : ℤ)) + 1 = -(0 - ((n + 1 : ℕ) : ℤ)); omega) _, e1, e2]
      simp only [Limits.comp_zero, smul_zero, Limits.zero_comp]

/-- `τK ⊗ τL → K ⊗ L` commutes with the differentials in positive degrees. -/
theorem muOut_d (j : ℕ) :
    muOut K L (j + 1) ≫ (mapBifunctor K L (curriedTensor A) (ComplexShape.down ℤ)).d
        (-(0 - ((j + 1 : ℕ) : ℤ))) (-(0 - (j : ℤ))) =
      (mapBifunctor (τ.obj K) (τ.obj L) (curriedTensor A) (ComplexShape.down ℕ)).d (j + 1) j ≫
        muOut K L j := by
  refine mapBifunctor.hom_ext (fun a b h ↦ ?_)
  rw [ι_muOut_assoc, mapBifunctor.d_eq, mapBifunctor.d_eq]
  simp only [Preadditive.comp_add, Preadditive.add_comp]
  rw [mapBifunctor.ι_D₁_assoc, mapBifunctor.ι_D₂_assoc, muSum, Category.assoc, Category.assoc,
    mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, muSum_d₁, muSum_d₂]

/-- In degree `0`, `τK ⊗ τL → K ⊗ L` lands in the cycles. -/
theorem muOut_zero_d :
    muOut K L 0 ≫ (mapBifunctor K L (curriedTensor A) (ComplexShape.down ℤ)).d
        (-(0 - ((0 : ℕ) : ℤ))) (-1) = 0 := by
  refine mapBifunctor.hom_ext (fun a b h ↦ ?_)
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by
    change a + b = 0 at h
    omega
  rw [ι_muOut_assoc, Limits.comp_zero, muSum, Category.assoc, mapBifunctor.d_eq,
    Preadditive.comp_add, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq' K L (curriedTensor A) (ComplexShape.down ℤ)
      (show (ComplexShape.down ℤ).Rel (-(0 - ((0 : ℕ) : ℤ))) (-1) by simp) _ _,
    mapBifunctor.d₂_eq' K L (curriedTensor A) (ComplexShape.down ℤ) _
      (show (ComplexShape.down ℤ).Rel (-(0 - ((0 : ℕ) : ℤ))) (-1) by simp) _]
  simp only [Linear.comp_units_smul, curriedTensor_map_app, curriedTensor_obj_map]
  erw [tensorHom_comp_whiskerRight_assoc, tensorHom_comp_whiskerLeft_assoc, ιτ_zero_d,
    ιτ_zero_d, MonoidalPreadditive.zero_tensor, MonoidalPreadditive.tensor_zero,
    Limits.zero_comp, Limits.zero_comp]
  simp only [smul_zero, add_zero]

/-- Degree `i` of `μ`: `muOut` lifted through the inclusion `ιτ` (by `liftCycles` in degree
`0`). -/
def muF (i : ℕ) : (τ.obj K ⊗ τ.obj L).X i ⟶ (τ.obj (K ⊗ L)).X i :=
  match i with
  | 0 => liftτ0 (K ⊗ L) (muOut K L 0) (muOut_zero_d K L)
  | n + 1 => liftτS (K ⊗ L) n (muOut K L (n + 1))

/-- `muF` followed by the inclusion is `muOut`. -/
@[reassoc]
theorem muF_ιτ (i : ℕ) : muF K L i ≫ ιτ (K ⊗ L) i = muOut K L i := by
  cases i with
  | zero => exact liftτ0_ιτ _ _ _
  | succ n => exact liftτS_ιτ _ _ _

/-- The product `μ : τ≥0 K ⊗ τ≥0 L → τ≥0 (K ⊗ L)`, built degree by degree. -/
def mu : τ.obj K ⊗ τ.obj L ⟶ τ.obj (K ⊗ L) where
  f := muF K L
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    have : Mono (ιτ (K ⊗ L) j) :=
      inferInstanceAs (Mono (((coch (K ⊗ L)).truncLE'ToRestriction eτ).f j))
    rw [← cancel_mono (ιτ (K ⊗ L) j), Category.assoc, Category.assoc, ιτ_comm']
    erw [muF_ιτ_assoc, muF_ιτ, muOut_d]
    rfl

end Mu

/-- The identity of `ℤ` into degree `0` of `ℤ[0]`, as a map into `(coch ℤ[0])_0`. -/
def epsZ : 𝟙_ A ⟶ (𝟙_ (ChainComplex A ℤ)).X (-(0 - ((0 : ℕ) : ℤ))) :=
  (singleObjXIsoOfEq (ComplexShape.down ℤ) 0 (𝟙_ A) (-(0 - ((0 : ℕ) : ℤ))) (by omega)).inv

/-- `epsZ` is a cycle: `ℤ[0]` has zero differentials. -/
theorem epsZ_d : epsZ ≫ (𝟙_ (ChainComplex A ℤ)).d (-(0 - ((0 : ℕ) : ℤ))) (-1) = 0 := by
  erw [HomologicalComplex.single_obj_d, Limits.comp_zero]

/-- Degree `0` of `ε`: `ℤ = 𝟙_0` into the cycles of `ℤ[0]`, through `liftCycles`. -/
def epsF : 𝟙_ A ⟶ (τ.obj (𝟙_ (ChainComplex A ℤ))).X 0 :=
  liftτ0 (𝟙_ (ChainComplex A ℤ)) epsZ epsZ_d

/-- The unit `ε : ℤ[0] → τ≥0 ℤ[0]`. -/
def eps : 𝟙_ (ChainComplex A ℕ) ⟶ τ.obj (𝟙_ (ChainComplex A ℤ)) :=
  mkHomFromSingle epsF fun k hk ↦ absurd hk (Nat.succ_ne_zero k)

/-- The lax structure of `τ≥0`, BUILT DIRECTLY: `ε = eps`, `μ = mu`. -/
def truncData : TruncData where
  ε := eps
  μ := mu

/-- The pin of `μ` holds for `truncData`. -/
theorem truncData_muPin : TruncMuPin truncData := by
  intro K L a b i h
  change _ ≫ muF K L i ≫ _ = _
  rw [muF_ιτ, ι_muOut]
  rfl

/-- The pin of `ε` holds for `truncData`. -/
theorem truncData_epsPin : TruncEpsPin truncData := by
  change eps.f 0 ≫ ιτ (𝟙_ (ChainComplex A ℤ)) 0 = _
  rw [eps, mkHomFromSingle_f, Category.assoc]
  erw [liftτ0_ιτ, show (singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ A)).hom = 𝟙 (𝟙_ A) from rfl,
    Category.id_comp]
  rfl

end DGNerve

end
