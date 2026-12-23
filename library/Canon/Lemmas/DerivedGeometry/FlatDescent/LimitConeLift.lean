import Canon.Lemmas.DerivedGeometry.FlatDescent.LimitConeExtension

/-!
# Extending families of modules over joins

A family of single modules on the faces of a join that ends in a diagram of modules, with the
algebras extended over the join, extends over the join above them if the cone of the value of the
diagram at the initial object is a quasi-isomorphism.

## Main results

* `DerivedGeometry.JoinLiftData.exists_lift`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat InfinityCat.ConeCylinder DerivedGeometry.Koszul
  SimplicialCategory CoherentNerve

namespace DerivedGeometry.JoinLiftData

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u + 1} Q]
  {P₀ : Type u} [Category.{u} P₀] {u' : P₀ ⥤ Q} {D : ModuleDiagram k (WithInitial P₀)} {n : ℕ}
  (S : JoinLiftData u' D n) (e' : Q ⥤ P₀) (h : e' ⋙ u' = 𝟭 Q)

/-- A chain of `Q`, in `P₀`. -/
abbrev back {m : ℕ} (ρ : ComposableArrows Q m) : (⊤ : (nerve P₀).Subcomplex).obj (op ⦋m⦌) :=
  ⟨ρ ⋙ e', trivial⟩

include h in
/-- A chain of `Q` comes back. -/
theorem transfer_back {m : ℕ} (ρ : ComposableArrows Q m) :
    transfer u' (back e' ρ) = ρ :=
  congrArg (fun E : Q ⥤ Q => ρ ⋙ E) h

include h in
/-- The objects at the last level are those of the diagram. -/
theorem obj_last_back (q : Q) :
    D.tuple (.of (e'.obj q)) = S.obj (.of q, Fin.last (n + 1)) :=
  (S.obj_last (.of (e'.obj q))).symm.trans
    (congrArg (fun E : Q ⥤ Q => S.obj (.of (E.obj q), Fin.last (n + 1))) h)

variable (φ : S.startModule.toDGModule ⟶ ModuleDiagram.pairModule S.scalars)
  {m : ℕ} (ρ : ComposableArrows Q m) {j : Level.{u} m} {d : SimplexCategoryᵒᵖ}

/-- The simplex of maps of a map to pairs, between the objects of the join. -/
noncomputable def joinValue (j : Level.{u} m)
    (b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d)
    (t : (Chains (apex m) (aboveApex m j)).obj d) :
    (sHom (S.obj (.star, 0)) (S.obj (.of (ρ.obj j.down), Fin.last (n + 1)))).obj d :=
  sCast (C := (moduleTuples k).Obj) rfl (S.obj_last_back e' h _) (S.coneExt φ (back e' ρ) j b t)

/-- With the values of the family on the corner the simplices there are those of the family. -/
theorem sigma_joinValue
    (hφ : ∀ (m : ℕ) (σ : (⊤ : (nerve P₀).Subcomplex).obj (op ⦋m⦌)) (j : Level.{u} m) d b
      (hb : b ∈ (levelCorner n).obj d) s, S.coneExt φ σ j b s = S.cornerMap σ j b hb s)
    {b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d}
    (hb : b ∈ (levelCorner n).obj d) (t : (Chains (apex m) (aboveApex m j)).obj d) :
    (⟨_, _, S.joinValue e' h φ ρ j b t⟩ : Σ X Y : (moduleTuples k).Obj, (sHom X Y).obj d) =
      ⟨_, _, cornerValue S.fam ρ j b hb t⟩ := by
  refine (mk_sCast _ _ _).trans ?_
  rw [hφ m _ j d b hb t]
  refine (mk_sCast _ _ _).trans ?_
  have key : ∀ {ρ₁ ρ₂ : ComposableArrows Q m}, ρ₁ = ρ₂ →
      (⟨_, _, cornerValue S.fam ρ₁ j b hb t⟩ : Σ X Y : (moduleTuples k).Obj, (sHom X Y).obj d) =
        ⟨_, _, cornerValue S.fam ρ₂ j b hb t⟩ := by
    rintro ρ₁ _ rfl
    rfl
  exact key (transfer_back e' h ρ)

include h in
/-- If the cone of the value is a quasi-isomorphism, the family extends over the join above the
algebras. -/
theorem exists_lift [Algebra ℚ k] (hΦ : IsQuasiIsoAtVertices D.complex.apexConeMap) :
    ∃ G : CoherentNerve.Family (join Q (n + 1)) S.obj,
      (∀ (r : ℕ) (x : (join Q (n + 1)).obj (op ⦋r⦌))
        (hx : x.1 ∈ (punctured Q (n + 1)).obj (op ⦋r⦌)) i j d s,
          G.app x i j d s = S.fam.app ⟨x.1, hx, x.2⟩ i j d s) ∧
      (∀ {r : ℕ} (x : (join Q (n + 1)).obj (op ⦋r⦌)) i j d s,
        ((moduleTuplesToAlgebras k).map _ _).app d (G.app x i j d s) = S.alg.app x i j d s) ∧
      ∀ {r : ℕ} (x : (join Q (n + 1)).obj (op ⦋r⦌)) i j d s, ∀ a,
        ((G.app x i j d s).1.app d (𝟙 d)).indexHom a ≠ none := by
  obtain ⟨φ, hφa, hφf⟩ := S.exists_hom_to_pairs hΦ
  have hV : ∀ (m : ℕ) (σ : (⊤ : (nerve P₀).Subcomplex).obj (op ⦋m⦌)) (j : Level.{u} m) d b
      (hb : b ∈ (levelCorner n).obj d) s, S.coneExt φ σ j b s = S.cornerMap σ j b hb s :=
    fun m σ j d b hb s => S.coneExt_eq_cornerMap φ σ b s hb (hφa m σ j d b hb s)
  have hW : ∀ d q (hq : (cubeFace n).app d q ∈ (levelCorner n).obj d),
      S.apexExt φ q = S.faceMap q hq := fun d q hq =>
    S.apexExt_eq_faceMap φ q hq (hφf d q hq)
  obtain ⟨G, hG, hGφ, hGH⟩ := exists_join_extension S.fam
    (fun d q => sCast rfl (S.obj_last .star).symm (S.apexExt φ q))
    (fun θ q => (congrArg (sCast _ _) (S.apexExt_map φ q θ)).trans (sCast_map _ _ θ _).symm)
    (fun d q hq => by
      apply eq_of_sigma_eq
      refine (mk_sCast _ _ _).trans ?_
      rw [hW d q (cubeFace_mem_of_isKnown hq)]
      refine (mk_sCast _ _ _).trans ?_
      rw [faceValue_of_isKnown S.fam _ hq])
    (fun e d q u h₁ h₂ he he' => by
      apply eq_of_sigma_eq
      refine (mk_sCast _ _ _).trans ?_
      rw [hW d _ (cubeFace_comp_mem he he' q u)]
      refine (mk_sCast _ _ _).trans ?_
      rw [faceValue_comp S.fam q u h₁ h₂])
    (fun m ρ j _ b t => S.joinValue e' h φ ρ j b t)
    (fun m ρ j {d d'} θ b t =>
      (congrArg (sCast _ _) (S.coneExt_map φ (back e' ρ) b t θ)).trans (sCast_map _ _ θ _).symm)
    (fun l m g ρ j d b t => congrArg (sCast _ _) (S.coneExt_comap φ (back e' ρ) b g j t))
    (fun m ρ i j d b t u => by
      apply eq_of_sigma_eq
      refine (mk_sCast _ _ _).trans ?_
      rw [coneExt_comp]
      refine sigma_sComp_congr (mk_sCast _ _ _).symm ((S.fam_baseChain (back e' ρ) u).symm.trans ?_)
      exact sigma_app_of_eq S.fam (x := ⟨_, baseChain_mem _⟩)
        (y := ⟨_, baseChain_mem _⟩) (congrArg (baseChain n) (transfer_back e' h ρ)) i j d u)
    (fun m ρ j d b t hk => (S.sigma_joinValue e' h φ ρ hV (mem_levelCorner_of_isKnown hk) t).trans
      (sigma_cornerValue_of_isKnown S.fam _ t hk))
    (fun m ρ j e d q b t h₁ h₂ he he' =>
      (S.sigma_joinValue e' h φ ρ hV (comp_mem_levelCorner he he' q b) t).trans
        (sigma_cornerValue_comp S.fam t he he' q b))
    (fun m ρ j d q b t => by
      apply eq_of_sigma_eq
      refine (mk_sCast _ _ _).trans ?_
      rw [eq_edge_top b]
      refine (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : (moduleTuples k).Obj, (sHom X Y).obj d))
        (S.coneExt_last φ (back e' ρ) t q)).trans ?_
      refine sigma_sComp_congr (mk_sCast _ _ _).symm ((S.fam_lastCone (back e' ρ) t).symm.trans ?_)
      exact sigma_app_of_eq S.fam (x := ⟨_, lastCone_mem _⟩)
        (y := ⟨_, lastCone_mem _⟩) (congrArg (lastCone n) (transfer_back e' h ρ)) _ _ d t)
  refine ⟨G, hG, fun {r} x i j d s => ?_, fun {r} x i j d s => ?_⟩
  · refine join_induction.{u, u + 1} (motive := fun r x i j d s => ∀ hx : x ∈ (join Q (n + 1)).obj
    (op ⦋r⦌),
      ((moduleTuplesToAlgebras k).map _ _).app d (G.app ⟨x, hx⟩ i j d s) =
        S.alg.app ⟨x, hx⟩ i j d s)
      (fun {l r} f x hx i j d s => ?_) (fun {r} x hx i j d s hx' => ?_) (fun d q hx => ?_)
      (fun m ρ j d b t hx => ?_) x.1 x.2 i j d s x.2
    · have h₁ := congrArg (((moduleTuplesToAlgebras k).map _ _).app d)
        (G.app_face f ⟨x, hx⟩ i j d s)
      have h₂ := S.alg.app_face f ⟨x, hx⟩ i j d s
      exact ⟨fun H _ => h₁.symm.trans ((H hx).trans h₂),
        fun H _ => h₁.trans ((H ((join Q (n + 1)).map f.op hx)).trans h₂.symm)⟩
    · rw [hG r ⟨x, hx'⟩ hx.1]
      exact S.map_fam ⟨x, hx.1, hx'⟩ i j d s
    · apply eq_of_sigma_eq
      refine (sigma_map_app_congr _ ((congrArg (fun p => (⟨_, _, p⟩ :
        Σ X Y : (moduleTuples k).Obj, (sHom X Y).obj d)) (hGφ d q)).trans (mk_sCast _ _ _))).trans
          ?_
      rw [map_apexExt]
      exact mk_sCast _ _ _
    · apply eq_of_sigma_eq
      refine (sigma_map_app_congr _ ((hGH m ρ j d b t).trans (mk_sCast _ _ _))).trans ?_
      refine (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d))
        (S.map_coneExt φ (back e' ρ) b t)).trans ((mk_sCast _ _ _).trans ?_)
      exact sigma_app_of_eq S.alg (x := ⟨_, joinChain_mem _⟩) (y := ⟨_, hx⟩)
        (congrArg (joinChain n) (transfer_back e' h ρ)) _ _ d (glue b t)
  · let NN : ∀ {d : SimplexCategoryᵒᵖ},
        (Σ X Y : (moduleTuples k).Obj, (sHom X Y).obj d) → Prop := fun {d} w =>
      ∀ a, (w.2.2.1.app d (𝟙 d)).indexHom a ≠ none
    refine join_induction.{u, u + 1} (motive := fun r x i j d s => ∀ hx : x ∈ (join Q (n + 1)).obj
      (op ⦋r⦌),
      NN ⟨_, _, G.app ⟨x, hx⟩ i j d s⟩)
      (fun {l r} f x hx i j d s => ?_) (fun {r} x hx i j d s hx' => ?_) (fun d q hx => ?_)
      (fun m ρ j d b t hx => ?_) x.1 x.2 i j d s x.2
    · have h₁ := congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : (moduleTuples k).Obj, (sHom X Y).obj d))
        (G.app_face f ⟨x, hx⟩ i j d s)
      exact ⟨fun H _ => h₁ ▸ H hx,
        fun H _ => h₁.symm ▸ H ((join Q (n + 1)).map f.op hx)⟩
    · rw [hG r ⟨x, hx'⟩ hx.1]
      exact S.fam_ne_none ⟨x, hx.1, hx'⟩ i j d s
    · rw [show (⟨_, _, G.app ⟨starChain Q n, hx⟩ _ _ d q⟩ :
        Σ X Y : (moduleTuples k).Obj, (sHom X Y).obj d) = ⟨_, _, S.apexExt φ q⟩ from
          (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : (moduleTuples k).Obj, (sHom X Y).obj d))
            (hGφ d q)).trans (mk_sCast _ _ _)]
      exact S.indexHom_ne_none_of_fibre (S.fibre_apexExt φ q)
    · rw [show (⟨_, _, G.app ⟨joinChain n ρ, hx⟩ _ _ d (glue b t)⟩ :
        Σ X Y : (moduleTuples k).Obj, (sHom X Y).obj d) =
          ⟨_, _, S.coneExt φ (back e' ρ) j b t⟩ from (hGH m ρ j d b t).trans (mk_sCast _ _ _)]
      exact S.indexHom_ne_none_of_fibre (S.fibre_coneExt φ (back e' ρ) b t)

end DerivedGeometry.JoinLiftData
