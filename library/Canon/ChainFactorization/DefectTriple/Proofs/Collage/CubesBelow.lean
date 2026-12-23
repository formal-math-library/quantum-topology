/-
Cubes below a manifold as a coherent nerve of a topological category.
-/
import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.UnionColimit
import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomFibre
import Canon.Bridge.Proofs.FactorizationHomology.Agree.FullParts
import Canon.ChainFactorization.DefectTriple.Proofs.SliceCofinal

/-!
# Cubes below a manifold

The pieces that are unions of cubes or one given manifold, with the rectilinear embeddings of
cubes in cubes, all embeddings of cubes in the manifold and its identity, form a topological
category.  In its coherent nerve the slice over the manifold on the unions of cubes is the
slice over the manifold on the unions of cubes in the families of pieces.

See more: Lurie, *Classification of topological field theories*, Construction 4.1.18.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.belowClass G`: the class of embeddings.
* `FieldTheoryResults.DefectTriple.isIso_belowSliceMap`: the comparison of slices.
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat FactorizationHomology
open FactorizationHomology.CubeCollage (unionPart unionsOver)
open FactorizationHomology.IsChiralHomology (pieceVertex)
open SSet.overVertex (fullSlice forget mapTo mapTo_forget)
open SSet.coneSlice (value)
open CategoryTheory.SimplicialNerve.HornFilling (pt mkChain le_of_mem chain_mono)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {n : ℕ} (G : FramedManifold n)

/-- Rectilinear embeddings of cubes, embeddings of cubes in `G`, and its identity. -/
def IsBelow {P Q : Piece n} (e : Emb1 P Q) : Prop :=
  match P, Q, e with
  | Sum.inl _, Sum.inl _, e => e.IsRect
  | Sum.inl _, Sum.inr X, _ => X = G
  | Sum.inr X, Sum.inr Y, e =>
      X = G ∧ Y = G ∧ HEq e (Emb1.id (Sum.inr G : Piece n))
  | Sum.inr _, Sum.inl _, _ => False

/-- These embeddings are closed under composition. -/
def belowClass : EmbClass n where
  mem e := IsBelow G e
  comp_mem {P Q R e e'} h h' := by
    rcases P with k | X
    · rcases Q with l | Y
      · rcases R with m | Z
        · exact (EmbClass.rect n).comp_mem (e := e) (e' := e') h h'
        · exact h'
      · rcases R with m | Z
        · exact h'.elim
        · exact h'.2.1
    · rcases Q with l | Y
      · exact h.elim
      · rcases R with m | Z
        · exact h'.elim
        · obtain ⟨rfl, rfl, he⟩ := h
          obtain ⟨-, rfl, he'⟩ := h'
          obtain rfl := eq_of_heq he
          obtain rfl := eq_of_heq he'
          exact ⟨rfl, rfl, heq_of_eq (Emb1.id_comp _)⟩

/-- The coherent nerve of the cubes below `G`. -/
abbrev belowNerve : SSet.{1} :=
  SimplicialNerve (EmbClass.Obj.{1} (belowClass G))

/-- The piece of a vertex. -/
abbrev belowPiece (v : (belowNerve G) _⦋0⦌) : Piece n :=
  (SSet.coneSlice.point v).down.1

/-- A vertex is a union of cubes. -/
abbrev IsCubePiece (v : (belowNerve G) _⦋0⦌) : Prop :=
  ∃ k, belowPiece G v = Sum.inl k

/-- The manifold as a vertex. -/
def topVertex : (belowNerve G) _⦋0⦌ :=
  (CoherentNerve.ofNerve _).app (op ⦋0⦌)
    (nerveEquiv.symm ⟨⟨Sum.inr G, rfl, rfl, HEq.rfl⟩⟩)

/-- The cubes below `G` among the families of pieces. -/
def belowMap : belowNerve G ⟶ (underlying (FrOp.proj.{1} n) : SSet.{1}) :=
  Subcomplex.lift (EmbClass.nerveMap.{1} (belowClass G)) (by
    rintro m S ⟨T, rfl⟩
    obtain ⟨h₁, h₂⟩ := (EmbClass.range_nerveMap_app (belowClass G) m).le
      ⟨T, rfl⟩
    refine (mem_underlying_proj_iff _).2 ⟨h₁, fun i j d e t k => ?_⟩
    obtain ⟨l, ε, hε, -⟩ := h₂ i j d e t k
    exact ⟨l, ε, hε, trivial⟩)

/-- The manifold goes to its family. -/
theorem belowMap_topVertex : (belowMap G).app _ (topVertex G) = pieceVertex (Sum.inr G) :=
  Subtype.ext (SSet.coneSlice.vertex_ext rfl)

variable {G}

/-- A simplex all whose vertices are unions of cubes goes to unions of cubes. -/
theorem belowMap_mem_unionPart {m : SimplexCategoryᵒᵖ} (S : (belowNerve G).obj m)
    (hS : ∀ a, ∃ k, (S.obj (pt a)).down.1 = Sum.inl k) :
    (belowMap G).app m S ∈ (unionPart.{1} n).obj m := by
  obtain ⟨h₁, h₂⟩ := (EmbClass.range_nerveMap_app.{1} (belowClass G) m).le ⟨S, rfl⟩
  refine (range_nerveMap_rect m).le ((EmbClass.range_nerveMap_app (EmbClass.rect n) m).ge
    ⟨h₁, fun i j d e t k => ?_⟩)
  obtain ⟨l, ε, hε, hm⟩ := h₂ i j d e t k
  refine ⟨l, ε, hε, ?_⟩
  obtain ⟨a, ha⟩ := hS i.as.down
  obtain ⟨b, hb⟩ := hS j.as.down
  have key : ∀ {P Q : Piece n} (ε : Emb1 P Q), P = Sum.inl a → Q = Sum.inl b →
      IsBelow G ε → (EmbClass.rect n).mem ε := by
    rintro P Q ε rfl rfl h
    exact h
  exact key ε (show (S.obj i).down.1 = _ from ha) (show (S.obj j).down.1 = _ from hb) hm

variable (G)

/-- The last vertex of a simplex of the slice on the cubes below `G` goes to the manifold. -/
theorem belowMap_last {m : SimplexCategoryᵒᵖ}
    (σ : (fullSlice (topVertex G) (IsCubePiece G) : SSet.{1}).obj m) :
    (underlying (FrOp.proj.{1} n) : SSet.{1}).map
      (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _)).op
      ((belowMap G).app _ σ.1.1) = pieceVertex (Sum.inr G) :=
  (NatTrans.naturality_apply (belowMap G) _ σ.1.1).symm.trans
    ((congrArg ((belowMap G).app _) σ.1.2).trans (belowMap_topVertex G))

/-- A simplex of the slice on the cubes below `G` goes to one on unions of cubes. -/
theorem belowMap_front {m : SimplexCategoryᵒᵖ}
    (σ : (fullSlice (topVertex G) (IsCubePiece G) : SSet.{1}).obj m) :
    (underlying (FrOp.proj.{1} n) : SSet.{1}).map (SSet.overVertex.initialFace m.unop).op
      ((belowMap G).app _ σ.1.1) ∈ (unionPart.{1} n).obj m := by
  let S : (belowNerve G).obj m :=
    (belowNerve G).map (SSet.overVertex.initialFace m.unop).op σ.1.1
  have e : (belowMap G).app m S = (underlying (FrOp.proj.{1} n) : SSet.{1}).map
      (SSet.overVertex.initialFace m.unop).op ((belowMap G).app _ σ.1.1) :=
    NatTrans.naturality_apply (belowMap G) (SSet.overVertex.initialFace m.unop).op σ.1.1
  rw [← e]
  refine belowMap_mem_unionPart S fun a => ?_
  obtain ⟨k, hk⟩ := σ.2 a
  exact ⟨k, (congrArg (fun v : (belowNerve G) _⦋0⦌ => belowPiece G v)
    (NatTrans.naturality_apply (forget (topVertex G))
      (SimplexCategory.const ⦋0⦌ m.unop a).op σ.1)).symm.trans hk⟩

/-- The slice on the cubes below `G` into that on the unions of cubes. -/
def belowSliceMap : (fullSlice (topVertex G) (IsCubePiece G) : SSet.{1}) ⟶
    (unionsOver.{1} (Sum.inr G : Piece n) : SSet.{1}) where
  app _ := ↾fun σ => ⟨⟨(belowMap G).app _ σ.1.1, belowMap_last G σ⟩, belowMap_front G σ⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext (Subtype.ext
    (NatTrans.naturality_apply (belowMap G) (SSet.overVertex.extendLast g.unop).op σ.1.1))

/-- A simplex of families over `G` on unions of cubes has data below `G`. -/
theorem isIn_of_mem_unionsOver {m : SimplexCategoryᵒᵖ}
    (τ : (unionsOver.{1} (Sum.inr G : Piece n) : SSet.{1}).obj m)
    (a b : Fin (m.unop.len + 1 + 1)) (L : SimplexCategoryᵒᵖ)
    (p : SimplicialNerve.HornFilling.Chain.{0} a b L) (t : stdSimplex ℝ (Fin (L.unop.len + 1))) :
    (belowClass G).IsIn (FrFam.simplexMap (value τ.1.1.1 p) t) := by
  obtain ⟨-, hall⟩ := (mem_underlying_proj_iff _).1 τ.1.1.2
  let F := (FrOp.{1} n).map (SSet.overVertex.initialFace m.unop).op τ.1.1.1
  obtain ⟨R, hR⟩ := (range_nerveMap_rect m).ge (show F ∈ (CubeUnions.{1} n).obj m from τ.2)
  have hfront : ∀ c : Fin (m.unop.len + 1), ∃ k, τ.1.1.1.obj (pt c.castSucc) =
      FrFam.single.{1} (Sum.inl k : Piece n) := fun c => by
    have h := congrArg (fun S : (FrOp.{1} n).obj m => S.obj (pt c)) hR
    obtain ⟨k, hk⟩ : ∃ k, (R.obj (pt c)).down.1 = Sum.inl k := by
      generalize R.obj (pt c) = o
      rcases o with ⟨⟨k | M, ho⟩⟩
      · exact ⟨k, rfl⟩
      · exact ho.elim
    refine ⟨k, Eq.trans ?_ (congrArg FrFam.single hk)⟩
    exact Eq.trans (by rfl) h.symm
  have hlast : τ.1.1.1.obj (pt (Fin.last _)) = FrFam.single.{1} (Sum.inr G : Piece n) :=
    congrArg (fun v : (underlying (FrOp.proj.{1} n) : SSet.{1}) _⦋0⦌ =>
      v.1.obj (pt (0 : Fin 1))) τ.1.2
  rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
  · obtain ⟨a', rfl⟩ : ∃ a', a = Fin.castSucc a' :=
      (Fin.exists_castSucc_eq.2 ((le_of_mem p (p.obj 0).left).2.trans_lt
        (Fin.castSucc_lt_last b')).ne).imp fun _ h => h.symm
    -- the chain avoids the last vertex
    let q : SimplicialNerve.HornFilling.Chain.{0} a' b' L := mkChain (fun k ↦
      { I := {c | (⟨c.down.castSucc⟩ : ULift.{0} _) ∈ (p.obj k).I}
        left := (p.obj k).left
        right := (p.obj k).right
        left_le := fun c hc ↦ ULift.down_le.1
          (Fin.castSucc_le_castSucc_iff.1 (le_of_mem p hc).1)
        le_right := fun c hc ↦ ULift.down_le.1
          (Fin.castSucc_le_castSucc_iff.1 (le_of_mem p hc).2) })
      fun _ _ h _ hc ↦ chain_mono p h hc
    let φ := (SSet.overVertex.initialFace m.unop).toOrderHom
    have hq : ((SimplicialThickening.functor φ.uliftMap).map (pt a') (pt b')).app L q = p :=
      SimplicialNerve.HornFilling.chain_ext fun k ↦ Set.ext fun c ↦ by
        refine ⟨?_, fun hc ↦ ?_⟩
        · rintro ⟨c', hc', rfl⟩
          exact hc'
        · obtain ⟨c', e⟩ := Fin.exists_castSucc_eq.2
            ((le_of_mem p hc).2.trans_lt (Fin.castSucc_lt_last b')).ne
          obtain rfl : (⟨c'.castSucc⟩ : ULift.{0} _) = c := ULift.ext _ _ e
          exact ⟨⟨c'⟩, hc, rfl⟩
    have hF := ((EmbClass.range_nerveMap_app (EmbClass.rect n) m).le ⟨R, rfl⟩).2
    rw [hR] at hF
    rw [← hq]
    intro k
    obtain ⟨l, ε, hε, hm⟩ := hF (pt a') (pt b') L q t k
    refine ⟨l, ε, hε, ?_⟩
    have key : ∀ {P Q : Piece n} (ε : Emb1 P Q), (EmbClass.rect n).mem ε → IsBelow G ε := by
      rintro (i | X) (j | Y) ε h
      exacts [h, h.elim, h.elim, h.elim]
    exact key ε hm
  · rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
    · obtain ⟨k₀, hk₀⟩ := hfront a'
      have key : ∀ {X Y : FrFam.{1} n} (f : X ⟶ Y), X = FrFam.single (Sum.inl k₀ : Piece n) →
          Y = FrFam.single (Sum.inr G : Piece n) → (EmbClass.all n).IsIn f →
            (belowClass G).IsIn f := by
        rintro _ _ f rfl rfl hf k
        obtain ⟨l, ε, hε, -⟩ := hf k
        obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact ⟨_, ε, hε, rfl⟩
      exact key _ hk₀ hlast (hall _ _ L p t)
    · let Z := (belowNerve G).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (topVertex G)
      obtain ⟨-, hZ⟩ := (EmbClass.range_nerveMap_app (belowClass G) (op ⦋0⦌)).le ⟨Z, rfl⟩
      have key : ∀ {X : FrFam.{1} n}, X = FrFam.single (Sum.inr G : Piece n) →
          (belowClass G).IsIn (FrFam.simplexMap (CoherentNerve.sId X L) t) := by
        rintro _ rfl
        let p₀ : SimplicialNerve.HornFilling.Chain.{0} (0 : Fin 1) (0 : Fin 1) L :=
          ((SimplicialThickening.functor
            (SimplexCategory.const ⦋m.unop.len + 1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).map
              (pt (Fin.last _)) (pt (Fin.last _))).app L p
        have h := hZ (pt (0 : Fin 1)) (pt (0 : Fin 1)) L p₀ t
        exact (congrArg (fun v => (belowClass G).IsIn (FrFam.simplexMap v t))
          (SSet.coneSlice.value_self ((EmbClass.nerveMap (belowClass G)).app _ Z) p₀)).mp h
      exact (congrArg (fun v => (belowClass G).IsIn (FrFam.simplexMap v t))
        (SSet.coneSlice.value_self τ.1.1.1 p)).mpr (key hlast)

/-- **The slice on the cubes below `G` is the slice on the unions of cubes.** -/
theorem isIso_belowSliceMap : IsIso (belowSliceMap G) := by
  have : ∀ m, IsIso ((belowSliceMap G).app m) := fun m => (isIso_iff_bijective _).2
    ⟨fun σ σ' h => by
      have h' : (belowMap G).app _ σ.1.1 = (belowMap G).app _ σ'.1.1 :=
        congrArg (fun w => w.1.1) h
      exact Subtype.ext (Subtype.ext (EmbClass.nerveMap_app_injective _ _
        (congrArg Subtype.val h'))),
    fun τ => by
      obtain ⟨S, hS⟩ := (EmbClass.range_nerveMap_app.{1} (belowClass G) _).ge
        ⟨((mem_underlying_proj_iff _).1 τ.1.1.2).1,
          fun i j d e t => isIn_of_mem_unionsOver G τ i.as.down j.as.down d e t⟩
      have hB : (belowMap G).app _ S = τ.1.1 := Subtype.ext hS
      let g := (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last (m.unop.len + 1))).op
      have hB' : (belowMap G).app _ ((belowNerve G).map g S) =
          (belowMap G).app _ (topVertex G) :=
        (NatTrans.naturality_apply (belowMap G) g S).trans
          ((congrArg ((underlying (FrOp.proj.{1} n) : SSet.{1}).map g) hB).trans
            (τ.1.2.trans (belowMap_topVertex G).symm))
      have hlast : (belowNerve G).map g S = topVertex G :=
        EmbClass.nerveMap_app_injective (belowClass G) _ (congrArg Subtype.val hB' :)
      refine ⟨⟨⟨S, hlast⟩, fun a => ?_⟩, ?_⟩
      · obtain ⟨R, hR⟩ := (range_nerveMap_rect m).ge
          (show (FrOp.{1} n).map (SSet.overVertex.initialFace m.unop).op τ.1.1.1 ∈
            (CubeUnions.{1} n).obj m from τ.2)
        have h := congrArg (fun S : (FrOp.{1} n).obj m => S.obj (pt a)) hR
        rcases hR' : (R.obj (pt a)).down with ⟨k | M, ho⟩
        · refine ⟨k, ?_⟩
          have e : FrFam.single.{1} (S.obj (pt a.castSucc)).down.1 =
              FrFam.single (R.obj (pt a)).down.1 :=
            (congrArg (fun T : (FrOp.{1} n).obj (op ⦋m.unop.len + 1⦌) => T.obj (pt a.castSucc))
              hS).trans ((show τ.1.1.1.obj (pt a.castSucc) =
                ((FrOp.{1} n).map (SSet.overVertex.initialFace m.unop).op τ.1.1.1).obj (pt a)
              from rfl).trans h.symm)
          refine Eq.trans ?_ ((congrFun (eq_of_heq (Sigma.mk.inj e).2) 0).trans
            (congrArg Subtype.val hR'))
          exact congrArg (fun T : (belowNerve G) _⦋0⦌ => belowPiece G T)
            (NatTrans.naturality_apply (forget (topVertex G)) _ _)
        · exact ho.elim
      · exact Subtype.ext (Subtype.ext hB)⟩
  exact NatIso.isIso_of_isIso_app _

end FieldTheoryResults.DefectTriple

end
