import Canon.Lemmas.Cluster.MutationFinite.ExtensionCheck

/-!
# The extensions of the representative of type elliptic `E₆` by one vertex

A certificate that every nonzero extension of the representative with entries at most two in
absolute value has an unbounded class.
-/

namespace Cluster.Quiv

/-- The part of the certificate for the new rows that begin with `[0, 0, -1]`. -/
def extTreeEightEllipticPart1 : ExtTree :=
  .branch
    (.big [2, 3, 8] [1] 2 0)
    (.big [1, 2, 3, 8] [2, 1, 3] 1 0)
    (.branch
      (.big [1, 2, 4, 8] [1, 2] 3 0)
      (.big [1, 2, 3, 4, 8] [1, 2, 3, 0, 4] 2 0)
      (.branch
        (.big [4, 5, 8] [1, 2] 1 0)
        (.branch
          (.big [1, 2, 6, 8] [1, 2] 3 0)
          (.big [1, 2, 4, 5, 6, 8] [1, 2, 3, 4] 5 0)
          (.branch
            (.big [6, 7, 8] [1, 2] 1 0)
            (.big [1, 2, 4, 5, 6, 7, 8] [1, 2, 3, 4, 5] 6 0)
            (.big [1, 2, 4, 5, 6, 8] [3, 2, 1, 5, 0, 5] 4 0)
            (.big [1, 2, 4, 5, 6, 7, 8] [1, 2, 3, 4, 6] 5 0)
            (.big [5, 7, 8] [2, 1] 2 0))
          (.big [1, 2, 4, 5, 6, 8] [1, 2, 3, 5] 4 0)
          (.big [1, 2, 6, 8] [1, 3] 2 0))
        (.branch
          (.big [1, 2, 6, 8] [1, 2] 3 0)
          (.branch
            (.big [6, 7, 8] [1] 2 0)
            (.big [1, 2, 6, 7, 8] [1, 2, 3] 4 0)
            (.big [1, 2, 3, 6, 8] [1, 2, 3, 0, 4] 2 0)
            (.big [1, 2, 6, 7, 8] [1, 2, 4] 3 0)
            (.big [6, 7, 8] [2] 1 0))
          (.branch
            (.big [6, 7, 8] [1, 2] 1 0)
            (.big [1, 2, 4, 6, 7, 8] [1, 4, 3, 2, 0, 5] 2 0)
            (.big [1, 2, 3, 4, 6, 7, 8] [1, 6, 4, 0, 3, 2, 5, 6, 4, 0] 6 3)
            (.big [1, 2, 4, 6, 7, 8] [5, 3, 1, 2, 0, 4] 2 0)
            (.big [2, 7, 8] [2, 1] 2 0))
          (.branch
            (.big [2, 7, 8] [0, 2, 1] 2 0)
            (.big [1, 2, 3, 6, 8] [1, 2, 4, 0, 3] 2 0)
            (.big [1, 2, 6, 7, 8] [1, 4, 2, 0] 3 2)
            (.big [1, 2, 6, 7, 8] [1, 2, 4] 3 0)
            (.big [6, 7, 8] [0] 2 1))
          (.big [1, 2, 6, 8] [1, 3] 2 0))
        (.branch
          (.big [1, 2, 6, 8] [1, 2] 3 0)
          (.big [1, 2, 4, 5, 6, 8] [1, 2, 4, 5] 3 0)
          (.branch
            (.big [6, 7, 8] [1, 2] 1 0)
            (.big [1, 2, 4, 5, 6, 7, 8] [1, 2, 4, 5, 6] 3 0)
            (.big [1, 2, 4, 5, 6, 8] [5, 1, 2, 4, 0, 3] 4 0)
            (.big [1, 2, 4, 6, 7, 8] [2, 5, 1, 3, 0, 4] 2 0)
            (.big [2, 7, 8] [2, 1] 2 0))
          (.branch
            (.big [5, 7, 8] [2, 1] 2 0)
            (.big [1, 2, 3, 6, 8] [1, 2, 4, 0, 3] 2 0)
            (.big [1, 2, 6, 7, 8] [1, 4, 2, 0] 3 2)
            (.big [1, 2, 6, 7, 8] [1, 2, 4] 3 0)
            (.big [6, 7, 8] [0] 2 1))
          (.big [1, 2, 6, 8] [1, 3] 2 0))
        (.big [2, 5, 8] [2, 1] 2 0))
      (.big [1, 2, 3, 4, 8] [1, 2, 4, 0, 3] 2 0)
      (.big [1, 2, 4, 8] [1, 3] 2 0))
    (.big [1, 2, 3, 8] [3, 1, 2] 1 0)
    (.big [2, 3, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1]` is correct. -/
theorem check_extTreeEightEllipticPart1 :
    extTreeEightEllipticPart1.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1]`. -/
def extTreeEightEllipticPart2 : ExtTree :=
  .branch
    (.big [1, 4, 8] [1, 2] 1 0)
    (.branch
      (.big [4, 5, 8] [1] 2 0)
      (.big [1, 4, 5, 8] [2, 1, 3] 1 0)
      (.branch
        (.big [1, 4, 6, 8] [1, 2] 3 0)
        (.big [1, 2, 3, 4, 6, 8] [1, 2, 3, 4] 5 0)
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 6, 7, 8] [1, 2, 3, 4, 5] 6 0)
          (.big [1, 2, 3, 4, 6, 8] [4, 2, 3, 1, 0, 5] 4 0)
          (.big [1, 2, 3, 4, 6, 7, 8] [1, 2, 3, 4, 6] 5 0)
          (.big [4, 7, 8] [2, 1] 2 0))
        (.big [1, 2, 3, 4, 6, 8] [1, 2, 3, 5] 4 0)
        (.big [1, 4, 6, 8] [1, 3] 2 0))
      (.big [1, 4, 5, 8] [3, 1, 2] 1 0)
      (.big [4, 5, 8] [2] 1 0))
    (.branch
      (.big [4, 5, 8] [1, 2] 1 0)
      (.branch
        (.big [1, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [1, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 8] [1, 2, 3, 4, 5] 6 0)
          (.big [1, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 7, 8] [3, 2, 6, 5, 1, 7, 0] 7 4)
          (.big [1, 2, 3, 4, 5, 6, 8] [4, 2, 1, 5, 3, 0, 6] 5 0)
          (.big [1, 2, 3, 4, 5, 6, 7, 8] [7, 3, 5, 1, 2, 4] 6 0)
          (.big [5, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [3, 7, 8] [0, 2, 1] 2 0)
          (.big [1, 2, 3, 4, 5, 6, 8] [1, 2, 3, 4, 6] 5 0)
          (.big [1, 2, 3, 4, 5, 6, 8] [1, 2, 3, 4, 6] 5 0)
          (.big [0, 1, 6, 7, 8] [2, 0, 1] 4 3)
          (.big [6, 7, 8] [0] 2 1))
        (.big [0, 6, 8] [1, 2] 1 0))
      (.branch
        (.big [1, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [1, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [1, 2, 3, 4, 6, 8] [4, 3, 1, 2, 0, 5] 3 0)
          (.big [1, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 6, 7, 8] [5, 3, 2, 1, 4, 0, 6] 3 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [3, 4, 2, 6, 1, 3, 0, 2, 8, 4, 5, 7, 6, 0, 8, 2] 8 7)
          (.big [1, 2, 3, 4, 6, 7, 8] [2, 1, 6, 3, 4, 0, 5] 3 0)
          (.big [3, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [3, 7, 8] [0, 2, 1] 2 0)
          (.big [0, 1, 2, 3, 4, 6, 8] [3, 4, 6, 5, 2, 0] 2 1)
          (.big [1, 2, 3, 6, 7, 8] [1, 2, 5, 3, 0] 4 3)
          (.big [0, 1, 6, 7, 8] [2, 0, 1] 4 3)
          (.big [6, 7, 8] [0] 2 1))
        (.big [0, 6, 8] [1, 2] 1 0))
      (.branch
        (.big [1, 6, 8] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [1, 6, 7, 8] [2, 1, 3] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 8] [1, 2, 3, 5, 6] 4 0)
          (.big [1, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 7, 8] [3, 6, 7, 2, 1, 5] 4 0)
          (.big [1, 2, 3, 4, 5, 6, 8] [2, 1, 3, 5, 6, 0, 4] 5 0)
          (.big [1, 2, 3, 4, 6, 7, 8] [6, 4, 3, 1, 2, 0, 5] 3 0)
          (.big [3, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [5, 7, 8] [2, 1] 2 0)
          (.big [0, 2, 3, 4, 5, 6, 8] [6, 3, 0, 4, 5, 2] 3 1)
          (.big [1, 2, 3, 6, 7, 8] [1, 2, 5, 3, 0] 4 3)
          (.big [0, 1, 6, 7, 8] [2, 0, 1] 4 3)
          (.big [6, 7, 8] [0] 2 1))
        (.big [0, 6, 8] [1, 2] 1 0))
      (.big [3, 5, 8] [2, 1] 2 0))
    (.branch
      (.big [3, 5, 8] [0, 2, 1] 2 0)
      (.branch
        (.big [0, 4, 6, 8] [1, 3] 2 0)
        (.big [1, 2, 3, 4, 6, 8] [1, 2, 4, 5] 3 0)
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 6, 7, 8] [1, 2, 4, 5, 6] 3 0)
          (.big [0, 1, 2, 3, 4, 6, 8] [3, 5, 6, 2, 0, 4] 2 1)
          (.big [0, 2, 3, 4, 6, 7, 8] [4, 6, 3, 0, 2, 5] 4 1)
          (.big [5, 7, 8] [2, 1] 2 0))
        (.big [0, 2, 3, 4, 6, 8] [2, 3, 4, 5] 1 0)
        (.big [0, 4, 6, 8] [1, 2] 3 0))
      (.big [1, 2, 3, 4, 5, 8] [1, 2, 5, 3, 0] 4 3)
      (.big [0, 1, 4, 5, 8] [2, 0, 1] 4 3)
      (.big [4, 5, 8] [0] 2 1))
    (.big [0, 4, 8] [1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1]` is correct. -/
theorem check_extTreeEightEllipticPart2 :
    extTreeEightEllipticPart2.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [0, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1]`. -/
def extTreeEightEllipticPart3 : ExtTree :=
  .branch
    (.big [4, 5, 8] [1] 2 0)
    (.big [1, 4, 5, 8] [2, 1, 3] 1 0)
    (.branch
      (.big [1, 4, 6, 8] [1, 2] 3 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [1, 4, 6, 7, 8] [1, 2, 3] 4 0)
        (.big [1, 2, 4, 6, 8] [1, 2, 3, 0, 4] 1 0)
        (.big [1, 4, 6, 7, 8] [1, 2, 4] 3 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [1, 2, 4, 6, 7, 8] [2, 4, 1, 3, 0, 5] 1 0)
        (.big [1, 2, 4, 5, 6, 7, 8] [2, 4, 1, 0, 1, 5, 6, 3, 1, 4] 5 1)
        (.big [1, 2, 4, 6, 7, 8] [5, 2, 1, 3, 0, 4] 1 0)
        (.big [4, 7, 8] [2, 1] 2 0))
      (.branch
        (.big [4, 7, 8] [0, 2, 1] 2 0)
        (.big [1, 2, 4, 6, 8] [1, 2, 4, 0, 3] 1 0)
        (.big [1, 4, 6, 7, 8] [1, 4, 2, 0] 3 2)
        (.big [1, 4, 6, 7, 8] [1, 2, 4] 3 0)
        (.big [6, 7, 8] [0] 2 1))
      (.big [1, 4, 6, 8] [1, 3] 2 0))
    (.big [1, 4, 5, 8] [3, 1, 2] 1 0)
    (.big [4, 5, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1]` is correct. -/
theorem check_extTreeEightEllipticPart3 :
    extTreeEightEllipticPart3.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [0, 0, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0]`. -/
def extTreeEightEllipticPart4 : ExtTree :=
  .branch
    (.big [4, 5, 8] [1, 2] 1 0)
    (.branch
      (.big [1, 6, 8] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [1, 6, 7, 8] [2, 1, 3] 1 0)
        (.big [1, 2, 4, 5, 6, 8] [2, 3, 4, 1, 0, 5] 1 0)
        (.big [1, 6, 7, 8] [3, 1, 2] 1 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [1, 2, 4, 5, 6, 7, 8] [3, 2, 1, 4, 5, 0, 6] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [5, 7, 6, 3, 4, 2, 0, 8, 7, 3, 0, 4, 1, 0, 5] 7 1)
        (.big [1, 2, 4, 5, 6, 7, 8] [3, 2, 6, 4, 1, 0, 5] 1 0)
        (.big [5, 7, 8] [2, 1] 2 0))
      (.branch
        (.big [5, 7, 8] [0, 2, 1] 2 0)
        (.big [1, 2, 4, 5, 6, 8] [3, 5, 2, 4, 0, 4] 1 0)
        (.big [0, 1, 5, 6, 7, 8] [3, 1, 0, 5, 4] 5 2)
        (.big [0, 1, 6, 7, 8] [2, 0, 1] 4 3)
        (.big [6, 7, 8] [0] 2 1))
      (.big [0, 6, 8] [1, 2] 1 0))
    (.branch
      (.big [1, 6, 8] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [1, 6, 7, 8] [2, 1, 3] 1 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 8] [5, 6, 4, 0, 1, 2, 3, 0, 6, 7, 0] 7 1)
        (.big [1, 6, 7, 8] [3, 1, 2] 1 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [7, 2, 4, 0, 3, 6, 1, 2, 5, 8, 6, 7, 0, 3, 6, 1, 5] 7 1)
        (.zero)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [2, 1, 4, 2, 3, 6, 2, 8, 7, 5, 1, 8, 0, 6] 8 0)
        (.big [6, 7, 8] [0, 1, 2] 1 0))
      (.branch
        (.big [0, 1, 2, 3, 4, 6, 7, 8] [2, 3, 5, 4, 1, 7, 6, 0, 3] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [5, 2, 4, 1, 6, 3, 5, 4, 0, 7, 1, 4, 8] 7 4)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [6, 4, 2, 8, 1, 3, 7, 5, 6, 1] 6 0)
        (.big [0, 1, 6, 7, 8] [2, 0, 1] 4 3)
        (.big [6, 7, 8] [0] 2 1))
      (.big [0, 6, 8] [1, 2] 1 0))
    (.branch
      (.big [1, 6, 8] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [1, 6, 7, 8] [2, 1, 3] 1 0)
        (.big [1, 2, 4, 5, 6, 8] [1, 5, 4, 2, 0, 3] 1 0)
        (.big [1, 6, 7, 8] [3, 1, 2] 1 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [1, 2, 4, 5, 6, 7, 8] [6, 1, 2, 4, 5, 0, 3] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [8, 5, 2, 6, 4, 7, 0, 3, 8, 1, 5, 2, 6, 8, 5, 8] 7 5)
        (.big [1, 2, 4, 5, 6, 7, 8] [6, 5, 3, 2, 4, 1, 0, 6] 1 0)
        (.big [5, 7, 8] [0, 2, 1] 2 0))
      (.branch
        (.big [5, 7, 8] [2, 1] 2 0)
        (.big [1, 2, 4, 5, 6, 8] [5, 2, 4, 1, 3, 0, 5] 1 0)
        (.big [0, 4, 5, 6, 7, 8] [3, 0, 5, 1, 4, 0, 2] 4 0)
        (.big [0, 1, 6, 7, 8] [2, 0, 1] 4 3)
        (.big [6, 7, 8] [0] 2 1))
      (.big [0, 6, 8] [1, 2] 1 0))
    (.big [4, 5, 8] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0]` is correct. -/
theorem check_extTreeEightEllipticPart4 :
    extTreeEightEllipticPart4.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [0, 0, 0, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1]`. -/
def extTreeEightEllipticPart5 : ExtTree :=
  .branch
    (.branch
      (.big [0, 4, 6, 8] [1, 3] 2 0)
      (.big [5, 6, 8] [0, 2, 0] 2 1)
      (.branch
        (.big [5, 7, 8] [0, 2] 1 0)
        (.big [5, 7, 8] [0, 2, 0] 2 1)
        (.big [0, 1, 2, 3, 4, 5, 6, 8] [4, 7, 2, 3, 6, 1, 5, 0, 3] 1 0)
        (.big [5, 7, 8] [2, 0] 2 1)
        (.big [5, 7, 8] [2] 1 0))
      (.big [5, 6, 8] [2, 0] 2 1)
      (.big [5, 6, 8] [2] 1 0))
    (.branch
      (.big [0, 4, 6, 8] [1, 3] 2 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [0, 4, 6, 7, 8] [1, 3, 4] 2 0)
        (.big [0, 2, 4, 6, 8] [1, 2, 4, 0, 3] 1 0)
        (.big [1, 6, 7, 8] [3, 1, 2] 1 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [0, 2, 4, 6, 7, 8] [4, 5, 2, 3, 0, 3] 1 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 8] [1, 5, 0, 2, 3, 6, 5, 1, 0, 4, 7, 3, 5] 3 0)
        (.big [1, 2, 4, 6, 7, 8] [5, 1, 3, 4, 2, 0, 5] 1 0)
        (.big [5, 7, 8] [2, 1] 2 0))
      (.branch
        (.big [4, 7, 8] [2, 1] 2 0)
        (.big [0, 2, 4, 6, 8] [1, 2, 3, 0, 4] 1 0)
        (.big [0, 2, 4, 6, 8] [1, 2, 3, 0, 4] 1 0)
        (.big [0, 1, 6, 7, 8] [2, 0, 1] 4 3)
        (.big [6, 7, 8] [0] 2 1))
      (.big [0, 4, 6, 8] [1, 2] 3 0))
    (.branch
      (.big [0, 4, 6, 8] [1, 3] 2 0)
      (.big [1, 4, 5, 6, 8] [3, 4, 1, 0] 2 1)
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [1, 4, 5, 6, 7, 8] [3, 5, 1, 4, 0, 1] 4 2)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [4, 2, 6, 1, 8, 5, 7, 0, 3] 4 1)
        (.big [0, 1, 4, 5, 7, 8] [2, 4, 5, 1, 0, 3, 4] 5 3)
        (.big [4, 7, 8] [0, 2, 1] 2 0))
      (.branch
        (.big [4, 7, 8] [2, 1] 2 0)
        (.big [0, 2, 4, 6, 8] [1, 2, 3, 0, 4] 1 0)
        (.big [0, 2, 4, 6, 8] [1, 2, 3, 0, 4] 1 0)
        (.big [0, 1, 6, 7, 8] [2, 0, 1] 4 3)
        (.big [6, 7, 8] [0] 2 1))
      (.big [0, 4, 6, 8] [1, 2] 3 0))
    (.big [0, 1, 4, 5, 8] [2, 0, 1] 4 3)
    (.big [4, 5, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1]` is correct. -/
theorem check_extTreeEightEllipticPart5 :
    extTreeEightEllipticPart5.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [0, 0, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0]`. -/
def extTreeEightEllipticPart6 : ExtTree :=
  .branch
    (.big [1, 4, 8] [1, 2] 1 0)
    extTreeEightEllipticPart3
    extTreeEightEllipticPart4
    extTreeEightEllipticPart5
    (.big [0, 4, 8] [1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0]` is correct. -/
theorem check_extTreeEightEllipticPart6 :
    extTreeEightEllipticPart6.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [0, 0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightEllipticPart3
    check_extTreeEightEllipticPart4
    check_extTreeEightEllipticPart5
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, -1]`. -/
def extTreeEightEllipticPart7 : ExtTree :=
  .branch
    (.big [4, 5, 8] [1] 2 0)
    (.big [1, 4, 5, 8] [2, 1, 3] 1 0)
    (.branch
      (.big [1, 4, 6, 8] [1, 2] 3 0)
      (.big [1, 2, 3, 4, 6, 8] [1, 3, 4, 5] 2 0)
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [1, 2, 3, 4, 6, 7, 8] [1, 3, 4, 5, 6] 2 0)
        (.big [1, 2, 3, 4, 6, 8] [5, 3, 1, 4, 0, 2] 4 0)
        (.big [1, 3, 4, 6, 7, 8] [5, 2, 1, 3, 0, 4] 1 0)
        (.big [4, 7, 8] [2, 1] 2 0))
      (.branch
        (.big [3, 7, 8] [2, 1] 2 0)
        (.big [0, 2, 3, 4, 6, 8] [1, 0, 2, 4, 5] 3 1)
        (.big [1, 4, 6, 7, 8] [1, 4, 2, 0] 3 2)
        (.big [1, 4, 6, 7, 8] [1, 2, 4] 3 0)
        (.big [6, 7, 8] [0] 2 1))
      (.big [1, 4, 6, 8] [1, 3] 2 0))
    (.big [1, 4, 5, 8] [3, 1, 2] 1 0)
    (.big [4, 5, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, -1]` is correct. -/
theorem check_extTreeEightEllipticPart7 :
    extTreeEightEllipticPart7.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [0, 0, 0, 1, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, 0]`. -/
def extTreeEightEllipticPart8 : ExtTree :=
  .branch
    (.big [4, 5, 8] [1, 2] 1 0)
    (.branch
      (.big [1, 6, 8] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [1, 6, 7, 8] [2, 1, 3] 1 0)
        (.big [1, 2, 3, 4, 5, 6, 8] [1, 3, 4, 5, 6] 2 0)
        (.big [1, 6, 7, 8] [3, 1, 2] 1 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 8] [6, 7, 5, 4, 3, 1] 2 0)
        (.big [1, 2, 3, 4, 5, 6, 8] [4, 1, 6, 5, 3, 0, 6, 2] 5 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 8] [7, 5, 1, 3, 2, 4, 0] 6 2)
        (.big [5, 7, 8] [2, 1] 2 0))
      (.branch
        (.big [3, 7, 8] [2, 1] 2 0)
        (.big [1, 2, 3, 4, 5, 6, 8] [6, 4, 1, 0, 2, 5] 3 0)
        (.big [0, 2, 3, 4, 5, 6, 8] [6, 1, 5, 0, 4, 2] 3 1)
        (.big [0, 1, 6, 7, 8] [2, 0, 1] 4 3)
        (.big [6, 7, 8] [0] 2 1))
      (.big [0, 6, 8] [1, 2] 1 0))
    (.branch
      (.big [1, 6, 8] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [1, 6, 7, 8] [2, 1, 3] 1 0)
        (.big [1, 2, 3, 4, 6, 8] [5, 4, 1, 3, 0, 2] 3 0)
        (.big [1, 6, 7, 8] [3, 1, 2] 1 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [1, 2, 3, 4, 6, 7, 8] [5, 3, 1, 4, 6, 0, 2] 3 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8] [6, 7, 6, 5, 0, 4, 7, 8, 3, 2, 6, 5, 1, 0, 3, 7, 1, 8] 3 1)
        (.big [1, 2, 3, 4, 6, 7, 8] [6, 5, 2, 3, 4, 0, 6, 1, 0] 3 1)
        (.big [3, 7, 8] [0, 2, 1] 2 0))
      (.branch
        (.big [3, 7, 8] [2, 1] 2 0)
        (.big [1, 2, 3, 4, 6, 8] [5, 2, 4, 3, 1, 0, 5] 3 0)
        (.big [0, 1, 3, 6, 7, 8] [3, 1, 0, 2, 5, 4] 5 2)
        (.big [0, 1, 6, 7, 8] [2, 0, 1] 4 3)
        (.big [6, 7, 8] [0] 2 1))
      (.big [0, 6, 8] [1, 2] 1 0))
    (.branch
      (.big [1, 6, 8] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [1, 6, 7, 8] [2, 1, 3] 1 0)
        (.big [0, 1, 3, 5, 6, 7, 8] [6, 4, 3, 1, 5, 2] 4 0)
        (.big [1, 6, 7, 8] [3, 1, 2] 1 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 8] [3, 7, 5, 1, 2, 0, 6] 4 2)
        (.big [1, 2, 3, 4, 5, 6, 8] [6, 2, 4, 5, 3, 0, 6, 1, 0] 5 1)
        (.big [1, 2, 3, 4, 5, 6, 7, 8] [4, 7, 1, 5, 0, 2, 6, 3] 4 0)
        (.big [3, 7, 8] [0, 2, 1] 2 0))
      (.branch
        (.big [5, 7, 8] [2, 1] 2 0)
        (.big [1, 2, 3, 4, 5, 6, 8] [6, 3, 4, 1, 2, 5] 6 0)
        (.big [0, 1, 5, 6, 7, 8] [3, 2, 0, 1, 5, 4] 5 2)
        (.big [0, 1, 6, 7, 8] [2, 0, 1] 4 3)
        (.big [6, 7, 8] [0] 2 1))
      (.big [0, 6, 8] [1, 2] 1 0))
    (.big [3, 5, 8] [0, 2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, 0]` is correct. -/
theorem check_extTreeEightEllipticPart8 :
    extTreeEightEllipticPart8.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [0, 0, 0, 1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, 1]`. -/
def extTreeEightEllipticPart9 : ExtTree :=
  .branch
    (.big [3, 5, 8] [2, 1] 2 0)
    (.branch
      (.big [0, 4, 6, 8] [1, 3] 2 0)
      (.branch
        (.big [6, 7, 8] [1] 2 0)
        (.big [0, 4, 6, 7, 8] [1, 3, 4] 2 0)
        (.big [0, 2, 3, 4, 6, 8] [1, 0, 2, 3, 5] 4 1)
        (.big [1, 6, 7, 8] [3, 1, 2] 1 0)
        (.big [6, 7, 8] [2] 1 0))
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 3, 4, 6, 7, 8] [5, 6, 4, 2, 3, 0] 4 1)
        (.big [1, 2, 3, 4, 6, 8] [1, 5, 2, 4, 3, 0, 5] 4 0)
        (.big [1, 2, 3, 4, 6, 7, 8] [6, 4, 3, 1, 5, 2] 6 0)
        (.big [5, 7, 8] [2, 1] 2 0))
      (.branch
        (.big [4, 7, 8] [2, 1] 2 0)
        (.big [0, 2, 3, 4, 6, 8] [1, 0, 2, 3, 4] 5 1)
        (.big [0, 2, 3, 4, 6, 8] [1, 0, 2, 3, 4] 5 1)
        (.big [0, 1, 6, 7, 8] [2, 0, 1] 4 3)
        (.big [6, 7, 8] [0] 2 1))
      (.big [0, 4, 6, 8] [1, 2] 3 0))
    (.branch
      (.big [0, 4, 6, 8] [1, 3] 2 0)
      (.big [1, 4, 5, 6, 8] [3, 4, 1, 0] 2 1)
      (.branch
        (.big [6, 7, 8] [1, 2] 1 0)
        (.big [0, 1, 4, 5, 7, 8] [2, 1, 0, 5, 3] 5 4)
        (.big [1, 2, 3, 4, 6, 8] [3, 0, 5, 1, 4, 3, 2] 4 3)
        (.big [0, 1, 4, 5, 7, 8] [2, 0, 4, 1, 5, 3] 5 4)
        (.big [3, 7, 8] [0, 2, 1] 2 0))
      (.branch
        (.big [4, 7, 8] [2, 1] 2 0)
        (.big [0, 2, 3, 4, 6, 8] [1, 0, 2, 3, 4] 5 1)
        (.big [0, 2, 3, 4, 6, 8] [1, 0, 2, 3, 4] 5 1)
        (.big [0, 1, 6, 7, 8] [2, 0, 1] 4 3)
        (.big [6, 7, 8] [0] 2 1))
      (.big [0, 4, 6, 8] [1, 2] 3 0))
    (.big [0, 1, 4, 5, 8] [2, 0, 1] 4 3)
    (.big [4, 5, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, 1]` is correct. -/
theorem check_extTreeEightEllipticPart9 :
    extTreeEightEllipticPart9.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [0, 0, 0, 1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1]`. -/
def extTreeEightEllipticPart10 : ExtTree :=
  .branch
    (.big [1, 4, 8] [1, 2] 1 0)
    extTreeEightEllipticPart7
    extTreeEightEllipticPart8
    extTreeEightEllipticPart9
    (.big [0, 4, 8] [1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1]` is correct. -/
theorem check_extTreeEightEllipticPart10 :
    extTreeEightEllipticPart10.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [0, 0, 0, 1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightEllipticPart7
    check_extTreeEightEllipticPart8
    check_extTreeEightEllipticPart9
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0]`. -/
def extTreeEightEllipticPart11 : ExtTree :=
  .branch
    (.big [2, 3, 8] [1, 2] 1 0)
    extTreeEightEllipticPart2
    extTreeEightEllipticPart6
    extTreeEightEllipticPart10
    (.big [2, 3, 8] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0]` is correct. -/
theorem check_extTreeEightEllipticPart11 :
    extTreeEightEllipticPart11.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightEllipticPart2
    check_extTreeEightEllipticPart6
    check_extTreeEightEllipticPart10
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, -2]`. -/
def extTreeEightEllipticPart12 : ExtTree :=
  .branch
    (.big [0, 2, 4, 8] [1, 3] 2 0)
    (.big [3, 4, 8] [0, 2, 0] 2 1)
    (.branch
      (.big [3, 5, 8] [0, 2] 1 0)
      (.big [3, 5, 8] [0, 2, 0] 2 1)
      (.branch
        (.big [0, 2, 6, 8] [1, 3] 2 0)
        (.big [3, 6, 8] [0, 2, 0] 2 1)
        (.branch
          (.big [3, 7, 8] [0, 2] 1 0)
          (.big [3, 7, 8] [0, 2, 0] 2 1)
          (.big [1, 2, 3, 4, 5, 6, 7, 8] [5, 3, 0, 6, 1, 3, 7, 2, 0, 4] 5 3)
          (.big [3, 7, 8] [2, 0] 2 1)
          (.big [3, 7, 8] [2] 1 0))
        (.big [3, 6, 8] [2, 0] 2 1)
        (.big [3, 6, 8] [2] 1 0))
      (.big [3, 5, 8] [2, 0] 2 1)
      (.big [3, 5, 8] [2] 1 0))
    (.big [3, 4, 8] [2, 0] 2 1)
    (.big [3, 4, 8] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, -2]` is correct. -/
theorem check_extTreeEightEllipticPart12 :
    extTreeEightEllipticPart12.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [0, 0, 1, -2] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, -1]`. -/
def extTreeEightEllipticPart13 : ExtTree :=
  .branch
    (.big [0, 2, 4, 8] [1, 3] 2 0)
    (.branch
      (.big [4, 5, 8] [1] 2 0)
      (.big [0, 2, 4, 5, 8] [1, 3, 4] 2 0)
      (.big [0, 2, 4, 5, 8] [1, 3, 4, 2, 0] 3 2)
      (.big [1, 4, 5, 8] [3, 1, 2] 1 0)
      (.big [4, 5, 8] [2] 1 0))
    (.branch
      (.big [4, 5, 8] [1, 2] 1 0)
      (.branch
        (.big [0, 2, 6, 8] [1, 3] 2 0)
        (.big [1, 2, 4, 5, 6, 8] [2, 3, 4, 5] 1 0)
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [1, 2, 4, 5, 6, 7, 8] [3, 5, 6, 4, 2] 1 0)
          (.big [0, 1, 2, 4, 5, 6, 8] [5, 4, 6, 3, 2, 1] 2 0)
          (.big [0, 2, 4, 5, 6, 7, 8] [6, 4, 1, 0, 5, 3] 4 2)
          (.big [5, 7, 8] [2, 1] 2 0))
        (.big [0, 2, 4, 5, 6, 8] [1, 3, 4, 5] 2 0)
        (.big [0, 2, 6, 8] [1, 2] 3 0))
      (.branch
        (.big [0, 2, 6, 8] [1, 3] 2 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [0, 2, 6, 7, 8] [1, 3, 4] 2 0)
          (.big [0, 2, 4, 6, 8] [1, 2, 4, 0, 3] 2 0)
          (.big [1, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 4, 6, 7, 8] [5, 6, 2, 4, 0, 3] 4 1)
          (.big [1, 2, 3, 4, 5, 6, 7, 8] [3, 5, 0, 6, 1, 4, 0, 6, 5, 6, 3, 7, 2, 0] 6 2)
          (.big [0, 2, 4, 6, 7, 8] [4, 2, 3, 1, 5, 0, 4] 2 0)
          (.big [3, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [2, 1] 2 0)
          (.big [0, 2, 4, 6, 8] [1, 2, 3, 0, 4] 2 0)
          (.big [0, 2, 6, 7, 8] [1, 0, 4, 2, 0] 3 2)
          (.big [0, 1, 6, 7, 8] [2, 0, 1] 4 3)
          (.big [6, 7, 8] [0] 2 1))
        (.big [0, 2, 6, 8] [1, 2] 3 0))
      (.branch
        (.big [0, 2, 6, 8] [1, 3] 2 0)
        (.branch
          (.big [6, 7, 8] [1] 2 0)
          (.big [0, 2, 6, 7, 8] [1, 3, 4] 2 0)
          (.big [0, 2, 4, 5, 6, 8] [1, 0, 2, 4, 5] 3 0)
          (.big [1, 6, 7, 8] [3, 1, 2] 1 0)
          (.big [6, 7, 8] [2] 1 0))
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 2, 5, 6, 7, 8] [5, 1, 4, 0, 2, 3] 4 0)
          (.big [0, 2, 4, 5, 6, 8] [4, 1, 3, 5, 2, 0, 3] 4 0)
          (.big [1, 2, 4, 5, 6, 7, 8] [6, 5, 2, 3, 1, 4] 6 0)
          (.big [3, 7, 8] [2, 1] 2 0))
        (.branch
          (.big [5, 7, 8] [2, 1] 2 0)
          (.big [0, 2, 4, 5, 6, 8] [1, 2, 0, 3, 4] 5 2)
          (.big [0, 2, 6, 7, 8] [1, 0, 4, 2, 0] 3 2)
          (.big [0, 1, 6, 7, 8] [2, 0, 1] 4 3)
          (.big [6, 7, 8] [0] 2 1))
        (.big [0, 2, 6, 8] [1, 2] 3 0))
      (.big [3, 5, 8] [2, 1] 2 0))
    (.branch
      (.big [2, 5, 8] [2, 1] 2 0)
      (.branch
        (.big [0, 2, 6, 8] [1, 3] 2 0)
        (.big [0, 2, 4, 6, 8] [1, 2, 4] 3 0)
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 2, 4, 6, 7, 8] [1, 2, 4, 5] 3 0)
          (.big [0, 2, 4, 6, 8] [1, 2, 3, 0, 4] 3 0)
          (.big [0, 2, 4, 6, 7, 8] [1, 2, 0, 3, 5] 4 0)
          (.big [5, 7, 8] [2, 1] 2 0))
        (.big [0, 2, 4, 6, 8] [1, 2, 3] 4 0)
        (.big [0, 2, 6, 8] [1, 2] 3 0))
      (.big [0, 2, 4, 5, 8] [1, 0, 4, 2, 0] 3 2)
      (.big [0, 1, 4, 5, 8] [2, 0, 1] 4 3)
      (.big [4, 5, 8] [0] 2 1))
    (.big [0, 2, 4, 8] [1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, -1]` is correct. -/
theorem check_extTreeEightEllipticPart13 :
    extTreeEightEllipticPart13.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [0, 0, 1, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0]`. -/
def extTreeEightEllipticPart14 : ExtTree :=
  .branch
    (.big [0, 2, 4, 8] [1, 3] 2 0)
    (.big [1, 2, 3, 4, 8] [3, 4, 1, 0] 2 1)
    (.branch
      (.big [4, 5, 8] [1, 2] 1 0)
      (.big [0, 1, 2, 3, 5, 8] [2, 0, 1, 5, 3] 5 4)
      (.branch
        (.big [0, 2, 6, 8] [1, 3] 2 0)
        (.big [1, 2, 3, 6, 8] [3, 4, 1, 0] 2 1)
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 7, 8] [2, 0, 1, 5, 3] 5 4)
          (.big [1, 2, 3, 4, 5, 6, 8] [1, 6, 3, 0, 5, 2, 4, 3, 1, 0] 5 1)
          (.big [0, 1, 2, 3, 7, 8] [2, 4, 0, 1, 5, 3] 5 4)
          (.big [2, 7, 8] [0, 2, 1] 2 0))
        (.branch
          (.big [2, 7, 8] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 7, 8] [2, 0, 1, 5, 3] 5 4)
          (.big [0, 2, 6, 7, 8] [1, 0, 4, 2, 0] 3 2)
          (.big [0, 1, 6, 7, 8] [2, 0, 1] 4 3)
          (.big [6, 7, 8] [0] 2 1))
        (.big [0, 2, 6, 8] [1, 2] 3 0))
      (.branch
        (.big [0, 2, 6, 8] [1, 3] 2 0)
        (.big [1, 2, 3, 6, 8] [3, 4, 1, 0] 2 1)
        (.branch
          (.big [6, 7, 8] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 7, 8] [2, 0, 1, 5, 3] 5 4)
          (.big [0, 1, 2, 3, 5, 8] [2, 1, 0, 5, 4, 3, 5] 3 0)
          (.big [0, 1, 2, 3, 5, 8] [2, 4, 5, 1, 0, 3, 4] 5 3)
          (.big [2, 7, 8] [0, 2, 1] 2 0))
        (.branch
          (.big [5, 7, 8] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 7, 8] [2, 0, 1, 5, 3] 5 4)
          (.big [0, 2, 6, 7, 8] [1, 0, 4, 2, 0] 3 2)
          (.big [0, 1, 6, 7, 8] [2, 0, 1] 4 3)
          (.big [6, 7, 8] [0] 2 1))
        (.big [0, 2, 6, 8] [1, 2] 3 0))
      (.big [2, 5, 8] [0, 2, 1] 2 0))
    (.big [0, 2, 3, 4, 8] [1, 2, 3, 0, 4] 1 0)
    (.big [0, 2, 4, 8] [1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0]` is correct. -/
theorem check_extTreeEightEllipticPart14 :
    extTreeEightEllipticPart14.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [0, 0, 1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1]`. -/
def extTreeEightEllipticPart15 : ExtTree :=
  .branch
    extTreeEightEllipticPart12
    extTreeEightEllipticPart13
    extTreeEightEllipticPart14
    (.big [0, 1, 2, 3, 8] [2, 0, 1] 4 3)
    (.big [2, 3, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1]` is correct. -/
theorem check_extTreeEightEllipticPart15 :
    extTreeEightEllipticPart15.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [0, 0, 1] = true :=
  ExtTree.check_branch (by decide)
    check_extTreeEightEllipticPart12
    check_extTreeEightEllipticPart13
    check_extTreeEightEllipticPart14
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0]`. -/
def extTreeEightEllipticPart16 : ExtTree :=
  .branch
    (.big [1, 2, 8] [1, 2] 1 0)
    extTreeEightEllipticPart1
    extTreeEightEllipticPart11
    extTreeEightEllipticPart15
    (.big [0, 2, 8] [1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0]` is correct. -/
theorem check_extTreeEightEllipticPart16 :
    extTreeEightEllipticPart16.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeEightEllipticPart1
    check_extTreeEightEllipticPart11
    check_extTreeEightEllipticPart15
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0]`. -/
def extTreeEightEllipticPart17 : ExtTree :=
  .branch
    (.big [0, 1, 8] [1] 2 0)
    (.big [0, 1, 8] [1, 0] 2 1)
    extTreeEightEllipticPart16
    (.big [0, 1, 8] [0, 1, 0] 2 1)
    (.big [0, 1, 8] [0, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0]` is correct. -/
theorem check_extTreeEightEllipticPart17 :
    extTreeEightEllipticPart17.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeEightEllipticPart16
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1]`. -/
def extTreeEightEllipticPart18 : ExtTree :=
  .branch
    (.big [0, 1, 8] [1] 2 0)
    (.branch
      (.big [1, 2, 8] [1] 2 0)
      (.branch
        (.big [2, 3, 8] [1] 2 0)
        (.big [1, 2, 3, 8] [1, 2] 3 0)
        (.big [1, 2, 3, 8] [1, 2, 0, 3] 2 0)
        (.big [1, 2, 3, 8] [1, 3] 2 0)
        (.big [2, 3, 8] [2] 1 0))
      (.branch
        (.big [1, 2, 3, 8] [1, 2] 3 0)
        (.branch
          (.big [1, 4, 8] [1] 2 0)
          (.big [1, 2, 3, 4, 8] [1, 2, 3] 4 0)
          (.big [1, 2, 3, 4, 8] [1, 2, 3, 0, 4] 3 0)
          (.big [1, 2, 3, 4, 8] [1, 2, 4] 3 0)
          (.big [0, 4, 8] [1] 2 0))
        (.branch
          (.big [1, 4, 8] [1] 2 0)
          (.big [0, 1, 2, 4, 8] [2, 3, 0, 4] 3 1)
          (.branch
            (.big [1, 4, 5, 8] [1, 2] 3 0)
            (.big [1, 2, 4, 5, 8] [1, 2, 3, 0, 4] 1 0)
            (.branch
              (.big [1, 6, 8] [1] 2 0)
              (.big [0, 1, 2, 4, 6, 8] [2, 3, 4, 5] 1 0)
              (.branch
                (.big [1, 6, 7, 8] [1, 2] 3 0)
                (.big [0, 1, 2, 4, 6, 7, 8] [2, 3, 4, 5, 6] 1 0)
                (.big [1, 2, 3, 4, 5, 6, 8] [1, 0, 3, 6, 4, 0, 5, 2, 1] 3 0)
                (.big [1, 2, 6, 7, 8] [1, 2, 4, 0, 3] 1 0)
                (.big [1, 6, 7, 8] [1, 3] 2 0))
              (.big [0, 1, 2, 4, 6, 8] [2, 3, 4, 5] 1 0)
              (.big [0, 6, 8] [1] 2 0))
            (.big [1, 2, 4, 5, 8] [1, 2, 4, 0, 3] 1 0)
            (.big [1, 4, 5, 8] [1, 3] 2 0))
          (.big [0, 2, 4, 8] [1, 2, 0, 3] 1 0)
          (.big [0, 4, 8] [1] 2 0))
        (.branch
          (.big [1, 4, 8] [1] 2 0)
          (.big [1, 2, 3, 4, 8] [1, 3, 4] 2 0)
          (.big [1, 2, 3, 4, 8] [1, 3, 4, 0, 2] 3 0)
          (.big [0, 2, 3, 4, 8] [1, 0, 2, 3] 4 1)
          (.big [0, 4, 8] [1] 2 0))
        (.big [1, 2, 3, 8] [1, 3] 2 0))
      (.branch
        (.big [0, 2, 3, 8] [3, 1] 2 0)
        (.branch
          (.big [1, 4, 8] [1] 2 0)
          (.big [0, 2, 4, 8] [1, 3] 2 0)
          (.big [0, 2, 4, 8] [1, 2, 0, 3] 2 0)
          (.big [0, 2, 4, 8] [1, 2] 3 0)
          (.big [0, 4, 8] [1] 2 0))
        (.big [1, 2, 3, 8] [3, 1, 0] 2 1)
        (.big [1, 2, 3, 8] [1, 3] 2 0)
        (.big [2, 3, 8] [0] 2 1))
      (.big [0, 2, 8] [1] 2 0))
    (.big [0, 1, 8] [0, 1] 2 0)
    (.big [0, 1, 8] [0] 2 1)
    (.big [0, 1, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1]` is correct. -/
theorem check_extTreeEightEllipticPart18 :
    extTreeEightEllipticPart18.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[2]`. -/
def extTreeEightEllipticPart19 : ExtTree :=
  .branch
    (.branch
      (.big [1, 2, 8] [1] 2 0)
      (.big [1, 2, 8] [1] 2 0)
      (.big [0, 1, 2, 8] [2, 3] 1 0)
      (.big [0, 2, 8] [1] 2 0)
      (.big [0, 2, 8] [1] 2 0))
    (.big [0, 1, 8] [0] 2 1)
    (.big [0, 1, 8] [0] 2 1)
    (.big [0, 1, 8] [0] 2 1)
    (.big [0, 1, 8] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[2]` is correct. -/
theorem check_extTreeEightEllipticPart19 :
    extTreeEightEllipticPart19.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [2] = true :=
  by decide +kernel

/-- The certificate for the one-vertex extensions of the representative of type elliptic `E₆`. -/
def extTreeEightElliptic : ExtTree :=
  .branch
    (.branch
      (.big [0, 1, 8] [1] 2 0)
      (.big [0, 1, 8] [1] 2 0)
      (.big [0, 1, 8] [1, 0] 2 1)
      (.big [0, 1, 8] [2] 1 0)
      (.big [0, 1, 8] [2] 1 0))
    (.branch
      (.big [0, 1, 8] [1] 2 0)
      (.big [0, 1, 8] [1] 2 0)
      (.big [0, 1, 8] [1, 0, 1] 2 0)
      (.big [0, 1, 8] [2] 1 0)
      (.big [0, 1, 8] [2] 1 0))
    extTreeEightEllipticPart17
    extTreeEightEllipticPart18
    extTreeEightEllipticPart19

/-- The certificate for the one-vertex extensions of type elliptic `E₆` is correct. -/
theorem check_extTreeEightElliptic :
    extTreeEightElliptic.check (repRows .ellipticE₆)
      (ExceptionalType.rank .ellipticE₆) [] [] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeEightEllipticPart17
    check_extTreeEightEllipticPart18
    check_extTreeEightEllipticPart19

end Cluster.Quiv
