import Canon.AlgebraicGeometry.FarguesFontaine.AffineGrassmannian.Schubert.Sanity
import Canon.AlgebraicGeometry.FarguesFontaine.BunG.ClassifyingStack

/-!
# Tests for sheaf torsors
-/

namespace ComplementaryLemmas.SheafTorsor.Sanity

universe w v u

open CategoryTheory Opposite CategoryTheory.PresheafOfGroups AlgebraicGroup.SchubertSanity

attribute [local instance] SheafTorsor.groupoid

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {𝒢 : Cᵒᵖ ⥤ GrpCat.{w}}

/-- The sections of a torsor over `U` are the multiples of any one of them. -/
noncomputable def orbitEquiv (P : SheafTorsor J 𝒢) {U : Cᵒᵖ} (p : P.obj.obj U) :
    𝒢.obj U ≃ P.obj.obj U :=
  Equiv.ofBijective (fun g ↦ g • p)
    ((Function.bijective_iff_existsUnique _).2 (existsUnique_smul_eq J 𝒢 P p))

/-- The equivariant bijection of the sections over `U` of two torsors that takes `p` to `q`. -/
noncomputable def translate {P Q : SheafTorsor J 𝒢} {U : Cᵒᵖ} (p : P.obj.obj U)
    (q : Q.obj.obj U) : P.obj.obj U ≃ Q.obj.obj U :=
  (orbitEquiv P p).symm.trans (orbitEquiv Q q)

theorem translate_smul {P Q : SheafTorsor J 𝒢} {U : Cᵒᵖ} (p : P.obj.obj U) (q : Q.obj.obj U)
    (g : 𝒢.obj U) : translate p q (g • p) = g • q :=
  congrArg (orbitEquiv Q q) ((orbitEquiv P p).symm_apply_apply g)

theorem map_from {T : C} (hT : Limits.IsTerminal T) (P : SheafTorsor J 𝒢) (p : P.obj.obj (op T))
    {U V : Cᵒᵖ} (f : U ⟶ V) : P.obj.map f (P.obj.map (hT.from U.unop).op p) =
      P.obj.map (hT.from V.unop).op p := by
  rw [← ConcreteCategory.comp_apply, ← P.obj.map_comp]
  exact congrArg (fun k ↦ P.obj.map k p) (Quiver.Hom.unop_inj (hT.hom_ext _ _))

/-- Two torsors with a section over a terminal object are isomorphic, by an isomorphism that takes
the one section to the other. -/
noncomputable def isoOfSections {T : C} (hT : Limits.IsTerminal T) {P Q : SheafTorsor J 𝒢}
    (p : P.obj.obj (op T)) (q : Q.obj.obj (op T)) : P ⟶ Q where
  iso := NatIso.ofComponents (fun U ↦ (translate (P.obj.map (hT.from U.unop).op p)
    (Q.obj.map (hT.from U.unop).op q)).toIso) (by
      intro U V f
      ext x
      obtain ⟨g, rfl⟩ := (orbitEquiv P (P.obj.map (hT.from U.unop).op p)).surjective x
      change translate _ _ (P.obj.map f (g • _)) = Q.obj.map f (translate _ _ (g • _))
      rw [P.map_smul, translate_smul, Q.map_smul, map_from, map_from, translate_smul])
  hom_smul U g x := by
    obtain ⟨g', rfl⟩ := (orbitEquiv P (P.obj.map (hT.from U.unop).op p)).surjective x
    change translate _ _ (g • g' • _) = g • translate _ _ (g' • _)
    rw [← mul_smul, translate_smul, translate_smul, mul_smul]

/-- The isomorphisms of a torsor with a section `p` over a terminal object `T` with a torsor `Q` are
the sections of `Q` over `T`. -/
noncomputable def homEquiv {T : C} (hT : Limits.IsTerminal T) {P : SheafTorsor J 𝒢}
    (p : P.obj.obj (op T)) (Q : SheafTorsor J 𝒢) : (P ⟶ Q) ≃ Q.obj.obj (op T) where
  toFun e := e.iso.hom.app (op T) p
  invFun q := isoOfSections hT p q
  left_inv e := by
    refine SheafTorsor.Iso.ext (Iso.ext (NatTrans.ext (funext fun U ↦ ?_)))
    ext x
    obtain ⟨g, rfl⟩ := (orbitEquiv P (P.obj.map (hT.from U.unop).op p)).surjective x
    change translate _ _ (g • _) = e.iso.hom.app U (g • _)
    rw [translate_smul, e.hom_smul]
    exact congrArg (g • ·) (NatTrans.naturality_apply e.iso.hom (hT.from U.unop).op p).symm
  right_inv q := by
    have h (R : SheafTorsor J 𝒢) (r : R.obj.obj (op T)) : R.obj.map (hT.from T).op r = r := by
      rw [hT.hom_ext (hT.from T) (𝟙 T)]
      exact congrArg (fun k : R.obj.obj (op T) ⟶ R.obj.obj (op T) ↦ k r) (R.obj.map_id (op T))
    change translate _ _ p = q
    have := translate_smul (P.obj.map (hT.from T).op p) (Q.obj.map (hT.from T).op q) 1
    rw [one_smul, one_smul, h, h] at this
    rwa [h, h]

/-- The trivial torsor: a sheaf of groups acting on itself by left translation. -/
def trivial (h : Presheaf.IsSheaf J (𝒢 ⋙ forget GrpCat)) : SheafTorsor J 𝒢 :=
  letI inst : ∀ U, MulAction (𝒢.obj U) ((𝒢 ⋙ forget GrpCat).obj U) := fun U ↦
    Monoid.toMulAction (𝒢.obj U)
  { obj := 𝒢 ⋙ forget GrpCat
    isSheaf := h
    mulAction := inst
    map_smul f g q := map_mul (𝒢.map f).hom g q
    isPretransitive _ := ⟨fun q q' ↦ ⟨q' * q⁻¹, inv_mul_cancel_right q' q⟩⟩
    eq_one_of_smul_eq _ _ hq := mul_eq_right.1 hq
    locallyNonempty X := J.superset_covering (fun Y f _ ↦ ⟨Y, 𝟙 Y, f, ⟨(1 : 𝒢.obj (op Y))⟩,
      Category.id_comp f⟩) (J.top_mem X) }

/-- The trivial torsor over `S`, as an object of the classifying stack. -/
def trivialOver (h : Presheaf.IsSheaf J (𝒢 ⋙ forget GrpCat)) (S : C) :
    (SheafTorsor.stack J 𝒢).obj (op S) :=
  SheafTorsor.restrict (Over.forget S) (trivial h)

/-- The isomorphisms of the trivial torsor over `S` with a torsor `P` are the sections of `P` over
`S`: a torsor is trivial exactly if it has a section. -/
noncomputable def trivialHomEquiv (h : Presheaf.IsSheaf J (𝒢 ⋙ forget GrpCat)) (S : C)
    (P : SheafTorsor (J.over S) ((Over.forget S).op ⋙ 𝒢)) :
    (trivialOver h S ⟶ (show (SheafTorsor.stack J 𝒢).obj (op S) from P)) ≃
      P.obj.obj (op (Over.mk (𝟙 S))) :=
  homEquiv Over.mkIdTerminal (show 𝒢.obj (op S) from 1) P

/-- The automorphisms of the trivial torsor over `S` are the sections of `𝒢` over `S`. -/
noncomputable def autTrivialEquiv (h : Presheaf.IsSheaf J (𝒢 ⋙ forget GrpCat)) (S : C) :
    Aut (trivialOver h S) ≃* 𝒢.obj (op S) where
  toFun e := (show 𝒢.obj (op S) from trivialHomEquiv h S _ e.hom)⁻¹
  invFun g := Groupoid.isoEquivHom (show SheafTorsor (J.over S) ((Over.forget S).op ⋙ 𝒢) from
    trivialOver h S) _ |>.symm ((trivialHomEquiv h S _).symm (show 𝒢.obj (op S) from g⁻¹))
  left_inv e := by
    refine Iso.ext ((trivialHomEquiv h S _).injective ?_)
    refine ((trivialHomEquiv h S _).apply_symm_apply _).trans ?_
    exact inv_inv (show 𝒢.obj (op S) from trivialHomEquiv h S _ e.hom)
  right_inv g := by
    refine (congrArg (fun x : 𝒢.obj (op S) ↦ x⁻¹)
      ((trivialHomEquiv h S _).apply_symm_apply _)).trans ?_
    exact inv_inv g
  map_mul' e e' := by
    have key : (show 𝒢.obj (op S) from trivialHomEquiv h S _ (e * e').hom) =
        (show 𝒢.obj (op S) from trivialHomEquiv h S _ e'.hom) *
          (show 𝒢.obj (op S) from trivialHomEquiv h S _ e.hom) :=
      (congrArg (fun x ↦ SheafTorsor.Iso.iso e.hom |>.hom.app (op (Over.mk (𝟙 S))) x)
        (mul_one (show 𝒢.obj (op S) from trivialHomEquiv h S _ e'.hom)).symm).trans
        (SheafTorsor.Iso.hom_smul e.hom (op (Over.mk (𝟙 S)))
          (show 𝒢.obj (op S) from trivialHomEquiv h S _ e'.hom) (show 𝒢.obj (op S) from 1))
    exact (congrArg (fun x : 𝒢.obj (op S) ↦ x⁻¹) key).trans (mul_inv_rev _ _)

/-- Over the members of a covering of `S` a torsor has a section. -/
theorem exists_locally_section (S : C) (P : SheafTorsor (J.over S) ((Over.forget S).op ⋙ 𝒢)) :
    ∃ R ∈ J S, ∀ ⦃T : C⦄ (f : T ⟶ S), R f → Nonempty (P.obj.obj (op (Over.mk f))) := by
  refine ⟨_, (J.mem_over_iff _).1 (P.locallyNonempty (Over.mk (𝟙 S))), fun T f hf ↦ ?_⟩
  obtain ⟨Y, a, b, ⟨q⟩, -⟩ := (Sieve.overEquiv_iff (Y := Over.mk (𝟙 S)) _ f).1 hf
  exact ⟨P.obj.map ((Over.homMk (𝟙 T) : Over.mk f ⟶ Over.mk (f ≫ 𝟙 S)) ≫ a).op q⟩

/-- Any two torsors over `S` are isomorphic over the members of a covering of `S`. -/
theorem exists_locally_iso (S : C) (P Q : (SheafTorsor.stack J 𝒢).obj (op S)) :
    ∃ R ∈ J S, ∀ ⦃T : C⦄ (f : T ⟶ S), R f →
      Nonempty (((SheafTorsor.stack J 𝒢).map f.op).toFunctor.obj P ⟶
        ((SheafTorsor.stack J 𝒢).map f.op).toFunctor.obj Q) := by
  obtain ⟨R, hR, p⟩ := exists_locally_section S P
  obtain ⟨R', hR', q⟩ := exists_locally_section S Q
  refine ⟨R ⊓ R', J.intersection_covering hR hR', fun T f hf ↦ ?_⟩
  have e (P : SheafTorsor (J.over S) ((Over.forget S).op ⋙ 𝒢))
      (h : Nonempty (P.obj.obj (op (Over.mk f)))) :
      Nonempty (P.obj.obj (op ((Over.map f).obj (Over.mk (𝟙 T))))) :=
    h.map (P.obj.map (Over.homMk (𝟙 T) : (Over.map f).obj (Over.mk (𝟙 T)) ⟶ Over.mk f).op)
  obtain ⟨p⟩ := e P (p f hf.1)
  obtain ⟨q⟩ := e Q (q f hf.2)
  exact ⟨isoOfSections (P := SheafTorsor.restrict (Over.map f) P)
    (Q := SheafTorsor.restrict (Over.map f) Q) Over.mkIdTerminal p q⟩

/-- A torsor under the trivial group has exactly one section over every object. -/
theorem nonempty_unique [∀ U, Subsingleton (𝒢.obj U)] (P : SheafTorsor J 𝒢) (X : C) :
    Nonempty (Unique (P.obj.obj (op X))) := by
  have h (U : Cᵒᵖ) : Subsingleton (P.obj.obj U) :=
    ⟨fun p q ↦ (orbitEquiv P p).symm.injective (Subsingleton.elim _ _)⟩
  have hR := P.locallyNonempty X
  have hx ⦃Y : C⦄ (f : Y ⟶ X)
      (hf : Sieve.generate (fun Y _ ↦ Nonempty (P.obj.obj (op Y))) f) :
      Nonempty (P.obj.obj (op Y)) := by
    obtain ⟨Z, a, b, ⟨q⟩, -⟩ := hf
    exact ⟨P.obj.map a.op q⟩
  obtain ⟨t, -⟩ := (isSheaf_iff_isSheaf_of_type J P.obj).1 P.isSheaf _ hR
    (fun Y f hf ↦ (hx f hf).some) (fun _ _ _ _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _)
  exact ⟨⟨⟨t⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩

/-- The classifying stack of the trivial group is a point: between any two objects over `S` there is
exactly one isomorphism. -/
theorem nonempty_unique_hom [∀ U, Subsingleton (𝒢.obj U)] (S : C)
    (P Q : SheafTorsor (J.over S) ((Over.forget S).op ⋙ 𝒢)) :
    Nonempty (Unique ((show (SheafTorsor.stack J 𝒢).obj (op S) from P) ⟶ Q)) := by
  have : ∀ U, Subsingleton (((Over.forget S).op ⋙ 𝒢).obj U) := fun U ↦
    inferInstanceAs (Subsingleton (𝒢.obj _))
  obtain ⟨p⟩ := nonempty_unique P (Over.mk (𝟙 S))
  obtain ⟨q⟩ := nonempty_unique Q (Over.mk (𝟙 S))
  exact ⟨(homEquiv Over.mkIdTerminal p.default Q).unique⟩

/-- The classifying stack has torsors that are not trivial: the torsor of a quadratic Galois
covering and the trivial torsor are two objects over the base that are not isomorphic. -/
theorem exists_isEmpty_iso :
    ∃ (C : Type) (_ : Category.{0} C) (J : GrothendieckTopology C) (𝒢 : Cᵒᵖ ⥤ GrpCat.{0}) (S : C)
      (P Q : (SheafTorsor.stack J 𝒢).obj (op S)), IsEmpty (P ≅ Q) :=
  ⟨GaloisSite, inferInstance, GrothendieckTopology.dense, galoisGroup, WithTerminal.star,
    trivialOver isSheaf_galoisGroup WithTerminal.star,
    SheafTorsor.restrict (Over.forget WithTerminal.star) galoisTorsor,
    ⟨fun e ↦ isEmpty_galoisTorsor_star.elim (trivialHomEquiv isSheaf_galoisGroup _ _ e.hom)⟩⟩

end ComplementaryLemmas.SheafTorsor.Sanity
